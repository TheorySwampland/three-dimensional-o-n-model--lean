module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint
public import Mathlib.Probability.Kernel.CondDistrib

/-! Disintegration of the actual free lattice law using the hidden-spin kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
open scoped ProbabilityTheory ENNReal

variable {β : ℝ} (hβ : 0 ≤ β) (Λ S : Finset Site) (σ₀ : SpinConfiguration 2)

local notation "G" => freeGraph hβ Λ
local notation "D" => observedSites Λ S
local notation "P" => ProbabilityMeasure.toMeasure (volumeLaw β Λ 0 σ₀)

/-- Sample on Λ and read the pinned region, with the prescribed exterior off Λ. -/
def project (ξ : Pattern 2 Λ) : Pattern 2 S := read S (fillRegion Λ σ₀ ξ)

/-- Extend an observed pattern to a full set of graph pins. -/
def extend (z : Pattern 2 S) : Pattern 2 Λ := read Λ (fillRegion S σ₀ z)

theorem project_cont : Continuous (project Λ S σ₀) :=
  (continuous_read _).comp (continuous_fill Λ σ₀)

theorem extend_cont : Continuous (extend Λ S σ₀) :=
  (continuous_read _).comp (continuous_fill S σ₀)

theorem extend_project (ξ : Pattern 2 Λ) (x : ↥Λ) (hx : x ∈ D) :
    extend Λ S σ₀ (project Λ S σ₀ ξ) x = ξ x := by
  have hi := (mem_observedSites Λ S x).mp hx
  simp [extend, project, LayerBridge.Exterior.read, fillRegion, hi]

theorem project_splice (η ξ : Pattern 2 Λ) :
    project Λ S σ₀ (splice D η ξ) = project Λ S σ₀ ξ := by
  funext z
  by_cases hz : z.val ∈ Λ
  · have h : (⟨z.val,hz⟩ : ↥Λ) ∈ D := (mem_observedSites Λ S _).mpr z.property
    simp only [project, LayerBridge.Exterior.read, fillRegion, dite_eq_left hz, splice, ite_eq_left h]
  simp [project, LayerBridge.Exterior.read, fillRegion, hz]

def complete (ξ η : Pattern 2 Λ) := fillRegion Λ σ₀ (splice D η ξ)

theorem complete_cont : Continuous (Function.uncurry (complete Λ S σ₀)) :=
  (continuous_fill Λ σ₀).comp ((continuous_splice D).comp continuous_swap)

theorem complete_measurable (ξ : Pattern 2 Λ) : Measurable (complete Λ S σ₀ ξ) :=
  (complete_cont Λ S σ₀).measurable.comp measurable_prodMk_left

def given (ξ : Pattern 2 Λ) : ProbabilityMeasure (SpinConfiguration 2) :=
  (hidden G D ξ).map (complete Λ S σ₀ ξ)

theorem given_measurable : Measurable fun ξ => (given hβ Λ S σ₀ ξ).toMeasure := by
  let κ : Kernel (Pattern 2 Λ) (Pattern 2 Λ) :=
    ⟨fun ξ => (hidden G D ξ).toMeasure, hidden_measurable G D⟩
  have hk : IsMarkovKernel κ := ⟨fun ξ => (hidden G D ξ).property⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have hm := ((measurable_const (a := (1 : ℝ≥0∞))).indicator
    ((complete_cont Λ S σ₀).measurable hs)).lintegral_kernel_prod_right' (κ := κ)
  simp only [given, ProbabilityMeasure.toMeasure_map, Measure.map_apply
    (complete_measurable Λ S σ₀ _) hs, ← lintegral_indicator_one
      ((complete_measurable Λ S σ₀ _) hs)]
  exact hm

open NonGaussian.Bridge.Prediction (fixedMean integral_density free_density)

/-- Evaluate the conditional law on any measurable observable. -/
theorem integral_given (ξ : Pattern 2 Λ) {F : SpinConfiguration 2 → ℝ} (hF : Measurable F) :
    (∫ σ, F σ ∂(given hβ Λ S σ₀ ξ).toMeasure) = fixedMean G D ξ (F ∘ fillRegion Λ σ₀) := by
  rw [given, ProbabilityMeasure.toMeasure_map, integral_map_of_stronglyMeasurable
    (complete_measurable Λ S σ₀ ξ) hF.stronglyMeasurable]
  exact hidden_read G D ξ (F ∘ fillRegion Λ σ₀)

theorem given_project (ξ : Pattern 2 Λ) :
    given hβ Λ S σ₀ (extend Λ S σ₀ (project Λ S σ₀ ξ)) = given hβ Λ S σ₀ ξ := by
  apply Subtype.ext
  change (given hβ Λ S σ₀ (extend Λ S σ₀ (project Λ S σ₀ ξ))).toMeasure =
    (given hβ Λ S σ₀ ξ).toMeasure
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_given hβ Λ S σ₀ _ F.continuous.measurable,
    integral_given hβ Λ S σ₀ _ F.continuous.measurable]
  exact NonGaussian.Bridge.Prediction.mean_congr G D
    (F := F ∘ fillRegion Λ σ₀) (extend_project Λ S σ₀ ξ)

def pinKernel : Kernel (Pattern 2 S) (SpinConfiguration 2) where
  toFun z := (given hβ Λ S σ₀ (extend Λ S σ₀ z)).toMeasure
  measurable' := (given_measurable hβ Λ S σ₀).comp (extend_cont Λ S σ₀).measurable

instance : IsMarkovKernel (pinKernel hβ Λ S σ₀) :=
  ⟨fun z => (given hβ Λ S σ₀ (extend Λ S σ₀ z)).property⟩

theorem pinKernel_project (ξ : Pattern 2 Λ) :
    pinKernel hβ Λ S σ₀ (project Λ S σ₀ ξ) = (given hβ Λ S σ₀ ξ).toMeasure :=
  congrArg ProbabilityMeasure.toMeasure (given_project hβ Λ S σ₀ ξ)

theorem integral_free {F : SpinConfiguration 2 → ℝ} (hF : Continuous F) :
    (∫ σ, F σ ∂P) =
      ∫ ξ, fixedMean G D ξ (F ∘ fillRegion Λ σ₀) ∂(pins G D).toMeasure := by
  rw [pins_read G D (hF.comp (continuous_fill Λ σ₀)), ← integral_density]
  simp only [free_density]
  exact integral_volumeLaw β Λ 0 σ₀ ⟨F,hF⟩

theorem joint :
    (P).map (fun σ => (read S σ, id σ)) =
      ((pins G D).toMeasure.map (project Λ S σ₀)) ⊗ₘ (pinKernel hβ Λ S σ₀) := by
  have hm := (continuous_read (N := 2) S).prodMk continuous_id
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  rw [integral_map_of_stronglyMeasurable hm.measurable F.continuous.stronglyMeasurable,
    integral_free hβ Λ S σ₀ (F := fun σ => F (read S σ, id σ)) (F.continuous.comp hm),
    Measure.integral_compProd (F.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_map_of_stronglyMeasurable (project_cont Λ S σ₀).measurable
      (F.continuous.stronglyMeasurable.integral_kernel_prod_right'
        (κ := pinKernel hβ Λ S σ₀))]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  dsimp only
  rw [pinKernel_project, given, ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable (f := fun y => F (project Λ S σ₀ ξ, y))
      (complete_measurable Λ S σ₀ ξ) (F.continuous.measurable.comp measurable_prodMk_left).stronglyMeasurable,
    ← hidden_read G D ξ]
  refine integral_congr_ae (.of_forall fun η => ?_)
  exact congrArg (fun z => F (z, complete Λ S σ₀ ξ η)) (project_splice Λ S σ₀ η ξ)

theorem pin_marginal :
    (P).map (read S) = (pins G D).toMeasure.map (project Λ S σ₀) := by
  have he := congrArg Measure.fst (joint hβ Λ S σ₀)
  rw [Measure.fst_compProd, Measure.fst,
    Measure.map_map measurable_fst ((continuous_read S).measurable.prodMk measurable_id)] at he
  exact he

theorem hasSpin : Nonempty (SpinConfiguration 2) := ⟨PhaseDiagram.XY.aligned⟩

attribute [local instance] hasSpin

theorem conditional :
    condDistrib id (read S) P =ᵐ[(P).map (read S)] pinKernel hβ Λ S σ₀ := by
  apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (continuous_read _).measurable measurable_id
  rw [pin_marginal hβ Λ S σ₀]
  exact joint hβ Λ S σ₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
