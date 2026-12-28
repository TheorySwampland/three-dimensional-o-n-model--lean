module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Exterior
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
public import Mathlib.Probability.Kernel.Composition.Lemmas

/-! # Processing a finite window of true spins

The joint probability laws keep the original observations. Any common
local function of the spins on the endpoint is obtained by a measurable
map of the finite pattern and therefore decreases relative entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

variable {U E : Type} [MeasurableSpace U] [MeasurableSpace E]

def information (ρ : Measure U) (κ η : Kernel U (SpinConfiguration 2))
    (B : Finset Site) : ℝ≥0∞ :=
  klDiv (ρ ⊗ₘ κ.map (read B)) (ρ ⊗ₘ η.map (read B))

theorem factors {B : Finset Site} {F : SpinConfiguration 2 → E}
    (hf : Measurable F) (hd : DependsOn F (B : Set Site)) :
    ∃ f : Pattern 2 B → E, Measurable f ∧ ∀ σ, f (read B σ) = F σ := by
  let z : SpinConfiguration 2 := fun _ => ⟨EuclideanSpace.single 0 1,
    mem_sphere_zero_iff_norm.mpr
      ((EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0)⟩
  refine ⟨F ∘ fillRegion B z,hf.comp (continuous_fill B z).measurable, fun σ => ?_⟩
  apply hd
  intro i hi
  rw [fillRegion,dite_eq_left (show i ∈ B from hi)]
  rfl

theorem project (ρ : Measure U) [IsFiniteMeasure ρ]
    (κ η : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ] [IsMarkovKernel η]
    {B : Finset Site} {F : SpinConfiguration 2 → E}
    (hf : Measurable F) (hd : DependsOn F (B : Set Site)) :
    klDiv (ρ ⊗ₘ κ.map F) (ρ ⊗ₘ η.map F) ≤ information ρ κ η B := by
  obtain ⟨f,hm,he⟩ := factors hf hd
  have hr := (continuous_read (N := 2) B).measurable
  have hc : Prod.map (@id U) F =
      Prod.map id f ∘ Prod.map id (read B) := by
    ext1 p
    exact Prod.ext rfl (he p.2).symm
  rw [information,Measure.compProd_map hf,Measure.compProd_map hf,
    Measure.compProd_map hr,Measure.compProd_map hr,hc,
    ← Measure.map_map (measurable_id.prodMap hm) (measurable_id.prodMap hr),
    ← Measure.map_map (measurable_id.prodMap hm) (measurable_id.prodMap hr)]
  exact klDiv_map_le _ _ (measurable_id.prodMap hm)

theorem information_mono (ρ : Measure U) [IsFiniteMeasure ρ]
    (κ η : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ] [IsMarkovKernel η]
    {B C : Finset Site} (h : B ⊆ C) :
    information ρ κ η B ≤ information ρ κ η C := by
  apply project ρ κ η (continuous_read B).measurable
  exact fun σ τ he => funext fun i => he i.val (h i.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
