module

public import WeakCoupling.Energy.Domains.Basic

/-!
# The free form represents the free operator

The free quadratic form is expressed through the energy-space embedding and satisfies
the coercive norm identity. Its weak equation is equivalent to the maximal free-operator
graph, so the associated operator is exactly the self-adjoint free fiber Hamiltonian.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace WeakCoupling.Energy.Domains

def freeForm (P : Fock.Momentum) : MathPhys.Form (EnergySpace P) :=
  innerₛₗ ℂ - Analysis.embeddingForm (Energy.embedding P)

theorem freeForm_apply (P : Fock.Momentum) (w u : EnergySpace P) :
    freeForm P w u = ⟪w,u⟫_ℂ - ⟪Energy.embedding P w,Energy.embedding P u⟫_ℂ := rfl

theorem freeForm_hermitian (P : Fock.Momentum) (w u : EnergySpace P) :
    freeForm P w u = star (freeForm P u w) := by
  simp only [freeForm_apply, star_sub, Complex.star_def, inner_conj_symm]

theorem freeForm_continuous (P : Fock.Momentum) :
    Continuous (fun p : EnergySpace P × EnergySpace P => freeForm P p.1 p.2) :=
  (continuous_fst.inner continuous_snd).sub
    (((Energy.embedding P).continuous.comp continuous_fst).inner
      ((Energy.embedding P).continuous.comp continuous_snd))

theorem freeForm_shifted_norm (P : Fock.Momentum) (u : EnergySpace P) :
    (freeForm P u u).re + ‖Energy.embedding P u‖^2 = ‖u‖^2 := by
  rw [freeForm_apply, Complex.sub_re]
  have hu := norm_sq_eq_re_inner (𝕜 := ℂ) u
  have hj := norm_sq_eq_re_inner (𝕜 := ℂ) (Energy.embedding P u)
  change ‖u‖^2 = (⟪u,u⟫_ℂ).re at hu
  change ‖Energy.embedding P u‖^2 = (⟪Energy.embedding P u,Energy.embedding P u⟫_ℂ).re at hj
  linarith

theorem freeForm_physical_energy (P : Fock.Momentum) (u : EnergySpace P) :
    (freeForm P u u).re = Energy.freeEnergy P (Energy.embedding P u) := by
  have h := Energy.embedding_norm_identity P u
  have hq := freeForm_shifted_norm P u
  linarith

/-- Free coercive data with shift one and both norm-equivalence constants one. -/
def freeEnergyForm (P : Fock.Momentum) : MathPhys.CoerciveForm (EnergySpace P) Fock.Space where
  embedding := Energy.embedding P
  embedding_injective := Energy.embedding_injective P
  embedding_dense := Energy.embedding_dense P
  form := freeForm P
  hermitian := freeForm_hermitian P
  continuous_form := freeForm_continuous P
  shift := 1
  lower := 1
  upper := 1
  lower_pos := zero_lt_one
  lower_le_upper := le_rfl
  lower_bound u := by simpa only [one_mul, MathPhys.Form.diagonal] using (freeForm_shifted_norm P u).symm.le
  upper_bound u := by simpa only [one_mul, MathPhys.Form.diagonal] using (freeForm_shifted_norm P u).le

/-- A weak equation in the physical embedding, expressed by its adjoint;
no ambient-domain norm is substituted for the energy norm. -/
theorem freeForm_weak_iff (P : Fock.Momentum) (u : EnergySpace P) (f : Fock.Space) :
    (∀ w, freeForm P w u = ⟪Energy.embedding P w,f⟫_ℂ) ↔
      u = (Energy.embedding P).adjoint (f + Energy.embedding P u) := by
  constructor
  · intro h
    apply ext_inner_left ℂ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right]
    have hw := h w
    rw [freeForm_apply] at hw
    linear_combination hw
  · intro h w
    have hw := congrArg (fun x : EnergySpace P => ⟪w,x⟫_ℂ) h
    rw [ContinuousLinearMap.adjoint_inner_right, inner_add_right] at hw
    rw [freeForm_apply]
    linear_combination hw

theorem sectorEnergyEmbedding_pairing (P : Fock.Momentum) (n : ℕ) (u v : Fock.Sector n) :
    ⟪Energy.sectorEmbedding P n u,v⟫_ℂ = ⟪u,Energy.sectorEmbedding P n v⟫_ℂ := by
  rw [← (Energy.physicalSector n).inner_map_map (Energy.sectorEmbedding P n u) v,
    ← (Energy.physicalSector n).inner_map_map u (Energy.sectorEmbedding P n v), L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Energy.sectorEmbedding_weighted_ae P n u,
    Energy.sectorEmbedding_weighted_ae P n v] with k hu hv
  rw [← hv, ← hu, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem energyEmbedding_pairing (P : Fock.Momentum) (x : EnergySpace P) (f : Fock.Space) :
    ⟪Energy.embedding P x,f⟫_ℂ =
      ⟪x,(Froehlich.Fiber.energyCoordinates P).symm (Energy.embedding P ((Froehlich.Fiber.energyCoordinates P).symm f))⟫_ℂ := by
  change ⟪Energy.embedding P x,f⟫_ℂ =
    ⟪Froehlich.Fiber.energyCoordinates P x,Energy.embedding P ((Froehlich.Fiber.energyCoordinates P).symm f)⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [Energy.embedding_apply, Energy.embedding_apply, LinearIsometryEquiv.apply_symm_apply]
  exact sectorEnergyEmbedding_pairing P n _ _

theorem energyEmbedding_adjoint_apply (P : Fock.Momentum) (f : Fock.Space) :
    (Energy.embedding P).adjoint f =
      (Froehlich.Fiber.energyCoordinates P).symm (Energy.embedding P ((Froehlich.Fiber.energyCoordinates P).symm f)) := by
  apply ext_inner_left ℂ
  intro x
  exact ((Energy.embedding P).adjoint_inner_right x f).trans (energyEmbedding_pairing P x f)

/-- The reciprocal multiplier is the adjoint between the two named
Hilbert coordinate spaces. Multiplication by the weight recovers the source. -/
theorem energyEmbedding_adjoint_weighted_ae (P : Fock.Momentum) (f : Fock.Space) (n : ℕ) :
    (fun k => (Froehlich.Fiber.energyWeight P n k : ℂ) •
      Energy.physicalSector n (Froehlich.Fiber.energyCoordinates P ((Energy.embedding P).adjoint f) n) k)
        =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (f n) := by
  rw [energyEmbedding_adjoint_apply, LinearIsometryEquiv.apply_symm_apply]
  have h := Energy.embedding_weighted_ae P ((Froehlich.Fiber.energyCoordinates P).symm f) n
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact h

/-- The weak free equation implies the full maximal multiplication equation,
with an square-summable output f, on every sector including vacuum. -/
theorem freeForm_weak_implies_graph (P : Fock.Momentum) (x : EnergySpace P) (f : Fock.Space)
    (h : ∀ w, freeForm P w x = ⟪Energy.embedding P w,f⟫_ℂ) :
    (Energy.embedding P x,f) ∈ (Energy.freeOperator P).graph := by
  have hx := (freeForm_weak_iff P x f).mp h
  apply (freeOperator_graph_ae_iff P _ _).mpr
  intro n
  have h2 := energyEmbedding_adjoint_weighted_ae P (f + Energy.embedding P x) n
  rw [← hx] at h2
  have headd : Energy.physicalSector n ((f + Energy.embedding P x) n) =
      Energy.physicalSector n (f n) + Energy.physicalSector n (Energy.embedding P x n) := by
    change Energy.physicalSector n (f n + Energy.embedding P x n) = _
    exact map_add (Energy.physicalSector n) _ _
  rw [headd] at h2
  filter_upwards [Energy.embedding_weighted_ae P x n, h2,
    Lp.coeFn_add (Energy.physicalSector n (f n)) (Energy.physicalSector n (Energy.embedding P x n))] with k h1 h2 ha
  simp only [Pi.add_apply] at ha
  rw [ha] at h2
  simp only [smul_eq_mul] at h1 h2
  rw [← h1] at h2
  have hs : (Froehlich.Fiber.energyWeight P n k : ℂ)^2 = 1 + (Froehlich.Fiber.freeSymbol P n k : ℂ) := by
    calc
      _ = ((Froehlich.Fiber.energyWeight P n k ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
      _ = ((1 + Froehlich.Fiber.freeSymbol P n k : ℝ) : ℂ) := congrArg Complex.ofReal (Froehlich.Fiber.energyWeight_sq P n k)
      _ = _ := by rw [Complex.ofReal_add, Complex.ofReal_one]
  change (Froehlich.Fiber.freeSymbol P n k : ℂ) * Energy.physicalSector n (Energy.embedding P x n) k = Energy.physicalSector n (f n) k
  linear_combination h2 - hs * Energy.physicalSector n (Energy.embedding P x n) k

theorem energyEmbedding_double_adjoint_ae (P : Fock.Momentum) (f : Fock.Space) (n : ℕ) :
    (fun k => (1 + (Froehlich.Fiber.freeSymbol P n k : ℂ)) *
      Energy.physicalSector n (Energy.embedding P ((Energy.embedding P).adjoint f) n) k)
        =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n (f n) := by
  filter_upwards [Energy.embedding_weighted_ae P ((Energy.embedding P).adjoint f) n,
    energyEmbedding_adjoint_weighted_ae P f n] with k h1 h2
  simp only [smul_eq_mul] at h1 h2
  rw [← h1] at h2
  have hs : (Froehlich.Fiber.energyWeight P n k : ℂ)^2 = 1 + (Froehlich.Fiber.freeSymbol P n k : ℂ) := by
    calc
      _ = ((Froehlich.Fiber.energyWeight P n k ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
      _ = ((1 + Froehlich.Fiber.freeSymbol P n k : ℝ) : ℂ) := congrArg Complex.ofReal (Froehlich.Fiber.energyWeight_sq P n k)
      _ = _ := by rw [Complex.ofReal_add, Complex.ofReal_one]
  linear_combination h2 - hs * Energy.physicalSector n (Energy.embedding P ((Energy.embedding P).adjoint f) n) k

/-- Every vector in the maximal free graph has an energy-coordinate
lift. The construction uses two reciprocal weights, not a formal unbounded product. -/
theorem freeOperator_graph_energyLift (P : Fock.Momentum) (u f : Fock.Space)
    (h : (u,f) ∈ (Energy.freeOperator P).graph) :
    Energy.embedding P ((Energy.embedding P).adjoint (f + u)) = u := by
  have hg := (freeOperator_graph_ae_iff P u f).mp h
  apply lp.ext
  funext n
  apply (Energy.physicalSector n).injective
  apply Lp.ext
  have h2 := energyEmbedding_double_adjoint_ae P (f + u) n
  have headd : Energy.physicalSector n ((f + u) n) = Energy.physicalSector n (f n) + Energy.physicalSector n (u n) := by
    change Energy.physicalSector n (f n + u n) = _
    exact map_add (Energy.physicalSector n) _ _
  rw [headd] at h2
  filter_upwards [h2, hg n, Lp.coeFn_add (Energy.physicalSector n (f n)) (Energy.physicalSector n (u n))]
    with k h2 hg ha
  simp only [Pi.add_apply] at ha
  rw [ha] at h2
  simp only [smul_eq_mul] at hg
  rw [← hg] at h2
  have hc : 1 + (Froehlich.Fiber.freeSymbol P n k : ℂ) ≠ 0 := by
    have hr : (1 + Froehlich.Fiber.freeSymbol P n k : ℝ) ≠ 0 := ne_of_gt (by linarith [Froehlich.Fiber.freeSymbol_nonneg P n k])
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using Complex.ofReal_ne_zero.mpr hr
  apply mul_left_cancel₀ hc
  exact h2.trans (by ring)

/-- Exact two-sided identification of the physical weak graph and the maximal
multiplication graph; both quantifiers range over the full stated domains. -/
theorem freeOperator_graph_weak_iff (P : Fock.Momentum) (u f : Fock.Space) :
    (u,f) ∈ (Energy.freeOperator P).graph ↔
      ∃ x : EnergySpace P, Energy.embedding P x = u ∧
        ∀ w, freeForm P w x = ⟪Energy.embedding P w,f⟫_ℂ := by
  constructor
  · intro h
    have hx := freeOperator_graph_energyLift P u f h
    refine ⟨(Energy.embedding P).adjoint (f + u),hx,?_⟩
    apply (freeForm_weak_iff P _ f).mpr
    rw [hx]
  · rintro ⟨x,hx,h⟩
    have hg := freeForm_weak_implies_graph P x f h
    rwa [hx] at hg

/-- The associated free operator is exactly the maximal physical multiplier,
including equality of its entire domain and action. -/
theorem freeOperator_eq_formOperator (P : Fock.Momentum) :
    Energy.freeOperator P = MathPhys.CoerciveForm.associatedOperator (freeEnergyForm P) := by
  apply le_antisymm
  · apply LinearPMap.le_of_le_graph
    rintro ⟨u,f⟩ h
    obtain ⟨x,hx,hweak⟩ := (freeOperator_graph_weak_iff P u f).mp h
    obtain ⟨hm,hv⟩ := MathPhys.CoerciveForm.associatedOperator_domain_of_equation (freeEnergyForm P) x f hweak
    exact (MathPhys.CoerciveForm.associatedOperator (freeEnergyForm P)).mem_graph_iff.mpr
      ⟨⟨Energy.embedding P x,hm⟩,hx,hv⟩
  · apply LinearPMap.le_of_le_graph
    intro p hp
    obtain ⟨x,hx⟩ := (MathPhys.CoerciveForm.associatedOperator (freeEnergyForm P)).mem_graph_iff'.mp hp
    rw [← hx]
    have hweak := MathPhys.CoerciveForm.associatedOperator_form_identity (freeEnergyForm P) x
    have hemb := MathPhys.CoerciveForm.formCoordinate_embedding (freeEnergyForm P) x
    change Energy.embedding P (MathPhys.CoerciveForm.formCoordinate (freeEnergyForm P) x) = (x : Fock.Space) at hemb
    have hg := freeForm_weak_implies_graph P
      (MathPhys.CoerciveForm.formCoordinate (freeEnergyForm P) x)
      (MathPhys.CoerciveForm.associatedOperator (freeEnergyForm P) x) hweak
    rwa [hemb] at hg

theorem freeOperator_isSelfAdjoint (P : Fock.Momentum) : IsSelfAdjoint (Energy.freeOperator P) := by
  rw [freeOperator_eq_formOperator]
  exact MathPhys.CoerciveForm.associatedOperator_isSelfAdjoint (freeEnergyForm P)

end WeakCoupling.Energy.Domains
