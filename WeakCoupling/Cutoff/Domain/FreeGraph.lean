module

public import WeakCoupling.Cutoff.Domain.FreeInverse

/-!
# The shifted inverse solves the free equation

The weighted inverse takes values in the maximal free operator domain. Its almost-
everywhere multiplier graph proves the shifted free equation on every input vector.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter
namespace WeakCoupling.Cutoff.Domain

variable (P : Fock.Momentum) (c : ℝ) (hc : 1 ≤ c)

theorem freeShiftInverse_free_graph (f : Fock.Space) :
    (freeShiftInverse P c hc f, f-(c : ℂ) • freeShiftInverse P c hc f) ∈ (Energy.freeOperator P).graph := by
  apply (Energy.Domains.freeOperator_graph_ae_iff P _ _).mpr
  intro n
  let u := freeShiftInverse P c hc f
  have hweight := freeShiftInverse_weighted_ae P c hc f n
  have he : Energy.physicalSector n ((f-(c : ℂ) • u) n)=
      Energy.physicalSector n (f n)-(c : ℂ) • Energy.physicalSector n (u n) := by
    change Energy.physicalSector n (f n-(c : ℂ) • u n)=_
    rw [map_sub,map_smul]
  change (fun K => (Froehlich.Fiber.freeSymbol P n K : ℂ) • Energy.physicalSector n (u n) K)
    =ᵐ[Fock.sectorMeasure n] Energy.physicalSector n ((f-(c : ℂ) • u) n)
  rw [he]
  filter_upwards [hweight,Lp.coeFn_sub (Energy.physicalSector n (f n)) ((c : ℂ) • Energy.physicalSector n (u n)),
    Lp.coeFn_smul (c : ℂ) (Energy.physicalSector n (u n))] with K hw hsub hsmul
  change (Froehlich.Fiber.freeSymbol P n K : ℂ)*Energy.physicalSector n (u n) K = _
  rw [hsub,Pi.sub_apply,hsmul,Pi.smul_apply]
  change (Froehlich.Fiber.freeSymbol P n K : ℂ)*Energy.physicalSector n (u n) K =
    Energy.physicalSector n (f n) K-(c : ℂ)*Energy.physicalSector n (u n) K
  change ((Froehlich.Fiber.freeSymbol P n K+c : ℝ) : ℂ)*Energy.physicalSector n (u n) K=Energy.physicalSector n (f n) K at hw
  push_cast at hw
  linear_combination hw

theorem freeShiftInverse_mem_free_domain (f : Fock.Space) :
    freeShiftInverse P c hc f ∈ (Energy.freeOperator P).domain :=
  (Energy.freeOperator P).mem_domain_of_mem_graph (freeShiftInverse_free_graph P c hc f)

theorem freeShiftInverse_free_equation (f : Fock.Space) :
    Energy.freeOperator P ⟨freeShiftInverse P c hc f,freeShiftInverse_mem_free_domain P c hc f⟩ +
      (c : ℂ) • freeShiftInverse P c hc f=f := by
  have he := (Energy.freeOperator P).mem_graph_snd_inj
    ((Energy.freeOperator P).mem_graph ⟨freeShiftInverse P c hc f,freeShiftInverse_mem_free_domain P c hc f⟩)
    (freeShiftInverse_free_graph P c hc f) rfl
  rw [he,sub_add_cancel]

end WeakCoupling.Cutoff.Domain
