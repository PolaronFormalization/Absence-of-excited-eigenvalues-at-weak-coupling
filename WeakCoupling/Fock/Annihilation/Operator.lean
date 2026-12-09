module

public import WeakCoupling.Fock.Annihilation.FixedBounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The bounded annihilation map into a fixed energy space

Injectivity of the energy embedding proves linearity of the fixed-energy reconstruction.
It defines a bounded operator from the free graph space to a Bochner energy space,
including the version over the restricted momentum measure.
-/

@[expose] public section

open Froehlich.Fiber (EnergySpace)

noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Classical
namespace WeakCoupling.Fock.Annihilation

def energyZeroFieldEmbedding :
    Lp (EnergySpace 0) 2 (volume : Measure Fock.Momentum) →L[ℂ]
      Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  (Energy.embedding 0).compLpL 2 volume

theorem energyZeroFieldEmbedding_injective : Function.Injective energyZeroFieldEmbedding := by
  intro u v huv
  apply Lp.ext
  filter_upwards [(Energy.embedding 0).coeFn_compLp u, (Energy.embedding 0).coeFn_compLp v]
    with k hu hv
  apply Energy.embedding_injective 0
  have he := congrArg (fun z : Lp Fock.Space 2 (volume : Measure Fock.Momentum) => z k) huv
  exact hu.symm.trans (he.trans hv)

def fixedPhysicalFieldMap (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K) :
    Energy.GraphSpace P →L[ℂ] Lp Fock.Space 2 (volume : Measure Fock.Momentum) :=
  (MathPhys.L2.boundedMultiplier (K.indicator (fun _ : Fock.Momentum => (1 : ℂ)))
    (measurable_const.indicator hK) (C := (1 : ℝ))
    (Eventually.of_forall (fun k => by
      by_cases hk : k ∈ K <;> simp [hk]))).comp
      (Fock.annihilationField.comp (numberCoordinates P))

section FixedSet
variable (P : Fock.Momentum) (K : Set Fock.Momentum) (hK : MeasurableSet K)
  (R : ℝ) (hR : 0 ≤ R) (hKR : ∀ k ∈ K, ‖k‖ ≤ R)

theorem fixedEnergyField_physical_map (x : Energy.GraphSpace P) :
    energyZeroFieldEmbedding (fixedEnergyField P K hK R hR hKR x) = fixedPhysicalFieldMap P K hK x := by
  apply Lp.ext
  have hm := MathPhys.L2.boundedMultiplier_ae (K.indicator (fun _ : Fock.Momentum => (1 : ℂ)))
    (measurable_const.indicator hK) (C := (1 : ℝ))
    (Eventually.of_forall (fun k => by by_cases hk : k ∈ K <;> simp [hk]))
    (Fock.annihilationField (numberCoordinates P x))
  filter_upwards [(Energy.embedding 0).coeFn_compLp (fixedEnergyField P K hK R hR hKR x),
    fixedEnergyField_embedding P K hK R hR hKR x, hm] with k hj hp hm
  have hleft : energyZeroFieldEmbedding (fixedEnergyField P K hK R hR hKR x) k =
      Energy.embedding 0 (fixedEnergyField P K hK R hR hKR x k) := hj
  have hright : (K.indicator (fun _ : Fock.Momentum => (1 : ℂ)) k) •
      Fock.annihilationField (numberCoordinates P x) k = fixedPhysicalFieldMap P K hK x k := hm
  rw [hleft, hp, ← hright]
  by_cases hk : k ∈ K <;> simp [hk]

def fixedEnergyFieldLinear :
    Energy.GraphSpace P →ₗ[ℂ] Lp (EnergySpace 0) 2 (volume : Measure Fock.Momentum) where
  toFun := fixedEnergyField P K hK R hR hKR
  map_add' x y := by
    apply energyZeroFieldEmbedding_injective
    rw [map_add, fixedEnergyField_physical_map, fixedEnergyField_physical_map,
      fixedEnergyField_physical_map, map_add]
  map_smul' c x := by
    apply energyZeroFieldEmbedding_injective
    rw [map_smul, fixedEnergyField_physical_map, fixedEnergyField_physical_map, map_smul]
    simp only [RingHom.id_apply]

def fixedEnergyFieldMap :
    Energy.GraphSpace P →L[ℂ] Lp (EnergySpace 0) 2 (volume : Measure Fock.Momentum) :=
  (fixedEnergyFieldLinear P K hK R hR hKR).mkContinuous (fixedFieldConstant P R)
    (fixedEnergyField_bound P K hK R hR hKR)

theorem fixedEnergyFieldMap_opNorm :
    ‖fixedEnergyFieldMap P K hK R hR hKR‖ ≤ fixedFieldConstant P R := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  exact fixedEnergyField_bound P K hK R hR hKR

def restrictedEnergyFieldMap :
    Energy.GraphSpace P →L[ℂ] Lp (EnergySpace 0) 2 ((volume : Measure Fock.Momentum).restrict K) :=
  (LpToLpRestrictCLM Fock.Momentum (EnergySpace 0) ℂ volume 2 K).comp
    (fixedEnergyFieldMap P K hK R hR hKR)

theorem restrictedEnergyFieldMap_physical (x : Energy.GraphSpace P) :
    ∀ᵐ k ∂((volume : Measure Fock.Momentum).restrict K),
      Energy.embedding 0 (restrictedEnergyFieldMap P K hK R hR hKR x k) =
        Fock.annihilationField (numberCoordinates P x) k := by
  have hj := ae_restrict_of_ae (s := K) (fixedEnergyField_embedding P K hK R hR hKR x)
  filter_upwards [LpToLpRestrictCLM_coeFn ℂ K (fixedEnergyField P K hK R hR hKR x),
    hj, ae_restrict_mem hK] with k hk hj hmem
  have he : restrictedEnergyFieldMap P K hK R hR hKR x k =
      fixedEnergyField P K hK R hR hKR x k := hk
  rw [he, hj, Set.indicator_of_mem hmem]

end FixedSet
end WeakCoupling.Fock.Annihilation
