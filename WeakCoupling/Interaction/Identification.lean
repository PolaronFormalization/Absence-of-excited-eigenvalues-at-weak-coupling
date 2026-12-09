module

public import WeakCoupling.Interaction.Limit
public import WeakCoupling.Energy.Embedding
public import WeakCoupling.Fock.Kernel.Scalar
public import Froehlich.Coupling.FiberForm

/-!
# The interaction in the library's signed convention

The cutoff coefficients and field operators used in the sector estimates agree with the
signed Fröhlich construction. Uniqueness of the ultraviolet limit then identifies the
singular interaction. The free forms agree because their energy embeddings agree. These
identities connect the estimates to the library's Hamiltonian without changing its form
domain.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section

open MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace WeakCoupling.Interaction

theorem cutoffFormFactorL2_eq (g Λ : ℝ) (hΛ : 0 < Λ) :
    cutoffFormFactorL2 g Λ hΛ = Froehlich.Signed.cutoffL2 g Λ := by
  apply Lp.ext
  exact (cutoffFormFactorL2_ae g Λ hΛ).trans (Froehlich.Signed.cutoffL2_ae g Λ).symm

theorem field_on_energy (P : _root_.Fock.Momentum) (f : _root_.Fock.OneParticleSpace)
    (u : EnergySpace P) :
    Fock.initialSmearedField f (Fock.numberFormRootInput (Energy.numberCoordinates P u)) =
      _root_.Fock.field f (Froehlich.Fiber.numberInput P u) := by
  let x := Fock.numberFormRootInput (Energy.numberCoordinates P u)
  have hg := congrArg LinearPMap.graph (Fock.scalar_field f)
  have hp : ((x : _root_.Fock.Space), Fock.initialSmearedField f x) ∈
      (_root_.Fock.field f).graph := by
    rw [← hg]
    exact (Fock.initialSmearedField f).mem_graph x
  obtain ⟨v, hv, hvalue⟩ := (_root_.Fock.field f).mem_graph_iff.mp hp
  have he : v = Froehlich.Fiber.numberInput P u := by
    apply Subtype.ext
    calc
      (v : _root_.Fock.Space) = (x : _root_.Fock.Space) := hv
      _ = Energy.embedding P u := Energy.numberCoordinates_intertwines P u
      _ = Froehlich.Fiber.energyEmbedding P u := congrArg (fun J => J u) (Energy.embedding_eq P)
      _ = (Froehlich.Fiber.numberInput P u : _root_.Fock.Space) := rfl
  simpa only [he] using hvalue.symm

theorem cutoffForm_eq (g Λ : ℝ) (hΛ : 0 < Λ) (P : _root_.Fock.Momentum)
    (w u : EnergySpace P) :
    cutoffForm g Λ hΛ P w u =
      Froehlich.Signed.Fiber.cutoffInteraction g Λ P w u := by
  rw [cutoffForm_apply, field_on_energy, cutoffFormFactorL2_eq,
    Energy.embedding_eq]
  exact ((Froehlich.Fiber.kineticEnergy P).fieldForm_eq_pairing _ w u).symm

private theorem cutoff_val_tendsto :
    Tendsto (fun Λ : Analysis.PositiveCutoff => (Λ : ℝ)) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  apply eventually_atTop.2
  refine ⟨⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1)⟩, ?_⟩
  intro Λ hΛ
  exact (le_max_left R 1).trans hΛ

/-- Both singular interactions are limits of exactly the same cutoff fields. -/
theorem form_eq (g : ℝ) (P : _root_.Fock.Momentum)
    (w u : EnergySpace P) :
    form g P w u = Froehlich.Signed.Fiber.interaction g P w u := by
  have hp := Analysis.Forms.boundedForm_eval_tendsto (cutoffForm_tendsto g P) w u
  have hq := (Froehlich.Signed.Fiber.cutoffInteraction_tendsto g P w u).comp cutoff_val_tendsto
  have he : (fun Λ : Analysis.PositiveCutoff => cutoffForm g Λ Λ.property P w u) =
      (fun Λ : Analysis.PositiveCutoff => Froehlich.Signed.Fiber.cutoffInteraction g Λ P w u) := by
    funext Λ
    exact cutoffForm_eq g Λ Λ.property P w u
  rw [he] at hp
  exact tendsto_nhds_unique hp hq

theorem freeForm_eq (P : _root_.Fock.Momentum) :
    Energy.Domains.freeForm P = Froehlich.Fiber.freeForm P := by
  ext w u
  rw [Energy.Domains.freeForm_apply, Froehlich.Fiber.freeForm_apply, Energy.embedding_eq]

end WeakCoupling.Interaction
