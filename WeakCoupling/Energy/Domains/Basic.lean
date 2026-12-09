module

public import WeakCoupling.Energy.FreeOperator
public import WeakCoupling.Energy.Number
public import WeakCoupling.Energy.OneParticle

/-!
# Weighted domains and maximal multiplication

Sectorwise weighted graphs assemble into a complete weighted domain on Fock space.
Almost-everywhere multiplication characterizes the graph of the free fiber operator and
proves that it is closed and densely defined.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace ENNReal
namespace WeakCoupling.Energy.Domains

section WeightedSum
variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℂ (E n)]
  (G : ∀ n, Analysis.WeightedGraph (E n) (E n))

/-- Exact weighted-domain record, using the maximal partial direct sum. -/
def sumWeightedGraph : Analysis.WeightedGraph (lp E 2) (lp E 2) where
  domain := (lp.directSum (E := E) (Energy.sectorWeightPartial G)).domain
  embedding := Energy.sumGraphEmbedding G
  embedding_injective := Energy.sumGraphEmbedding_injective G
  embedding_norm_le := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖Analysis.diagonalLinear (fun n => (G n).embedding)
      (fun n => (G n).embedding_norm_le) x‖ ≤ 1 * ‖x‖
    exact lp.diagonalMap_norm_le (fun n => (G n).embedding) zero_le_one
      (fun n => (G n).embedding_norm_le) x
  embedding_dense := Energy.sumGraphEmbedding_dense G
  product := (lp.directSum (E := E) (Energy.sectorWeightPartial G)).toFun
  embedding_mem := fun x => (Energy.sumGraphEmbedding_range G).subset ⟨x, rfl⟩
  product_embedding := by
    intro x
    have hg : (Energy.sumGraphEmbedding G x, x) ∈
        (lp.directSum (E := E) (Energy.sectorWeightPartial G)).graph := by
      rw [lp.directSum_graph_iff]
      intro n
      have h := (Energy.sectorWeightPartial G n).mem_graph
        ⟨(G n).embedding (x n), (G n).embedding_mem (x n)⟩
      rw [Energy.sectorWeight_embedding] at h
      exact h
    exact (lp.directSum (E := E) (Energy.sectorWeightPartial G)).mem_graph_snd_inj
      ((lp.directSum (E := E) (Energy.sectorWeightPartial G)).mem_graph _) hg rfl
  embedding_product := by
    intro u
    apply lp.ext
    funext n
    change (G n).embedding (lp.directSum (E := E) (Energy.sectorWeightPartial G) u n) = (u : lp E 2) n
    rw [lp.directSum_apply]
    exact (G n).embedding_product _

/-- The physical weighted domain carries the product norm, inherited through
an onto isometry, rather than the ambient subtype norm. -/
def weightedSumCoordinates :
    Analysis.WeightedDomain (sumWeightedGraph G) ≃ₗᵢ[ℂ] lp E 2 :=
  Analysis.weightedDomainIsometry (sumWeightedGraph G)

example [∀ n, CompleteSpace (E n)] :
    CompleteSpace (Analysis.WeightedDomain (sumWeightedGraph G)) := inferInstance

theorem weightedSum_norm_sq (u : Analysis.WeightedDomain (sumWeightedGraph G)) :
    ‖u‖ ^ 2 = ∑' n, ‖lp.directSum (E := E) (Energy.sectorWeightPartial G)
      (show (sumWeightedGraph G).domain from u) n‖ ^ 2 := by
  rw [Analysis.weightedDomain_norm]
  exact Analysis.lp_norm_sq _
end WeightedSum

theorem energyEmbedding_product (P : Fock.Momentum) (u : (Energy.weightOperator P).domain) :
    Energy.embedding P ((Froehlich.Fiber.energyCoordinates P).symm (Energy.weightOperator P u)) = (u : Fock.Space) := by
  apply lp.ext
  funext n
  change Energy.sectorEmbedding P n
    (Froehlich.Fiber.energyCoordinates P ((Froehlich.Fiber.energyCoordinates P).symm (Energy.weightOperator P u)) n) = (u : Fock.Space) n
  rw [LinearIsometryEquiv.apply_symm_apply]
  have he := (lp.directSum_apply (E := Fock.Sector) (Energy.sectorWeightOperator P) u n).symm
  change Energy.sectorWeightOperator P n
    (lp.directSumInput (E := Fock.Sector) (Energy.sectorWeightOperator P) u n) = Energy.weightOperator P u n at he
  rw [← he]
  exact Energy.sectorEmbedding_weight P n _

/-- The accepted energy construction is a complete physical weighted domain
with its maximal weight-multiplication operator. -/
def energyWeightedGraph (P : Fock.Momentum) : Analysis.WeightedGraph Fock.Space (EnergySpace P) where
  domain := (Energy.weightOperator P).domain
  embedding := Energy.embedding P
  embedding_injective := Energy.embedding_injective P
  embedding_norm_le := Energy.embedding_opNorm P
  embedding_dense := Energy.embedding_dense P
  product := (Froehlich.Fiber.energyCoordinates P).symm.toLinearMap.comp (Energy.weightOperator P).toFun
  embedding_mem := Energy.embedding_mem_domain P
  product_embedding := by
    intro x
    apply Energy.embedding_injective P
    change Energy.embedding P ((Froehlich.Fiber.energyCoordinates P).symm
      (Energy.weightOperator P ⟨Energy.embedding P x, Energy.embedding_mem_domain P x⟩)) = Energy.embedding P x
    exact energyEmbedding_product P _
  embedding_product := energyEmbedding_product P

section MaximalMultiplication
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem realMultiplier_graph_ae_iff (m : X → ℝ) (u v : Lp ℂ 2 μ) :
    (u,v) ∈ (MathPhys.L2.realMultiplier m μ).graph ↔
      (fun x => (m x : ℂ) • u x) =ᵐ[μ] v := by
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := (MathPhys.L2.realMultiplier m μ).mem_graph_iff.mp h
    simpa only [hw, hv] using MathPhys.L2.realMultiplier_ae m w
  · intro h
    let w : (MathPhys.L2.realMultiplier m μ).domain := ⟨u, ⟨v,h⟩⟩
    apply (MathPhys.L2.realMultiplier m μ).mem_graph_iff.mpr
    refine ⟨w, rfl, ?_⟩
    apply Lp.ext
    exact (MathPhys.L2.realMultiplier_ae m w).symm.trans h
end MaximalMultiplication

theorem freeOperator_graph_ae_iff (P : Fock.Momentum) (u v : Fock.Space) :
    (u,v) ∈ (Energy.freeOperator P).graph ↔
      ∀ n, (fun k => (Froehlich.Fiber.freeSymbol P n k : ℂ) • Energy.physicalSector n (u n) k) =ᵐ[Fock.sectorMeasure n]
        Energy.physicalSector n (v n) := by
  constructor
  · intro h
    obtain ⟨w, hw, hv⟩ := (Energy.freeOperator P).mem_graph_iff.mp h
    simpa only [hw, hv] using Energy.freeOperator_ae P w
  · intro h
    obtain ⟨hu, hv⟩ := (Energy.freeOperator_domain_action_iff P u v).mpr h
    exact (Energy.freeOperator P).mem_graph_iff.mpr ⟨⟨u,hu⟩, rfl, hv⟩

theorem freeOperator_closed (P : Fock.Momentum) : (Energy.freeOperator P).IsClosed := by
  change IsClosed ((Energy.freeOperator P).graph : Set (Fock.Space × Fock.Space))
  have he : ((Energy.freeOperator P).graph : Set (Fock.Space × Fock.Space)) =
      ⋂ n, (fun p : Fock.Space × Fock.Space =>
        (Energy.physicalSector n (p.1 n), Energy.physicalSector n (p.2 n))) ⁻¹'
          ((MathPhys.L2.realMultiplier (H := ℂ) (Froehlich.Fiber.freeSymbol P n) (Fock.sectorMeasure n)).graph :
            Set (Fock.AmbientSector n × Fock.AmbientSector n)) := by
    ext p
    rcases p with ⟨u,v⟩
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact (freeOperator_graph_ae_iff P u v).trans
      (forall_congr' (fun n => (realMultiplier_graph_ae_iff _ _ _).symm))
  rw [he]
  apply isClosed_iInter
  intro n
  have hc : Continuous (fun p : Fock.Space × Fock.Space =>
      (Energy.physicalSector n (p.1 n), Energy.physicalSector n (p.2 n))) :=
    ((Energy.physicalSector n).continuous.comp
      ((lp.evalCLM ℂ Fock.Sector 2 n).continuous.comp continuous_fst)).prodMk
        ((Energy.physicalSector n).continuous.comp
          ((lp.evalCLM ℂ Fock.Sector 2 n).continuous.comp continuous_snd))
  exact (MathPhys.L2.realMultiplier_closed (μ := Fock.sectorMeasure n)
    (H := ℂ) (Froehlich.Fiber.freeSymbol_measurable P n)).preimage hc

theorem freeOperator_dense (P : Fock.Momentum) :
    Dense ((Energy.freeOperator P).domain : Set Fock.Space) := by
  change Dense ((Energy.graphWeightOperator P).domain : Set Fock.Space)
  rw [← Energy.graphEmbedding_range P]
  exact Energy.graphEmbedding_dense P

end WeakCoupling.Energy.Domains
