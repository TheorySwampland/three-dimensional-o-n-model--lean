module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Angle
import all ONModel3D.StatisticalMechanics.LayerBridge.Patch.Approximate

/-! Approximate a square event simultaneously for the critical
magnetic plane and the reference Haar measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Core Rim Base Outer rim separate trial readings radial density)
open Cross.Plane (State value agrees)

variable {S : Mask h} {J : Type} (b : Bin S J) (j : J)

open scoped ENNReal
open LayerBridge.Patch (exists_continuous_bounded_approx)

def mark := (b.cell j).indicator (fun _ => (1:ℝ))

def reading (f : Test (Patch h)) : readings :=
  ⟨f.comp (coord h),fun _ _ he => congrArg f (coord_depends h he)⟩

theorem bridge :
    ∃ f : ℕ → Test (Patch h), (∀ n, ‖(reading (f n)).val‖ ≤ 1) ∧
      (∀ᵐ σ ∂vacuum, Tendsto (fun n => f n (coord h σ)) atTop (𝓝 (b.mark j (coord h σ)))) ∧
      ∀ᵐ x ∂prior (Patch h), Tendsto (fun n => f n x) atTop (𝓝 (b.mark j x)) := by
  let μ := vacuum.map (coord h)
  let ρ := (2:ℝ≥0∞)⁻¹ • (μ + prior (Patch h))
  have hm := (coord h).continuous.measurable
  have hu : μ Set.univ = 1 := by
    rw [show μ = vacuum.map (coord h) from rfl,Measure.map_apply hm MeasurableSet.univ,
      Set.preimage_univ,measure_univ]
  have : IsProbabilityMeasure ρ := ⟨by
    unfold ρ
    rw [smul_apply,add_apply,hu,measure_univ,one_add_one_eq_two,smul_eq_mul,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hh : Measurable (b.mark j) := measurable_const.indicator (b.cell_measurable j)
  have hb (x : Config (Patch h)) : |b.mark j x| ≤ 1 := by
    by_cases ht : x ∈ b.cell j <;> simp [mark,ht]
  obtain ⟨f,hf,ht⟩ := exists_continuous_bounded_approx ρ hh zero_le_one (.of_forall hb)
  unfold ρ at ht
  rw [Measure.ae_ennreal_smul_measure_iff (by norm_num : (2:ℝ≥0∞)⁻¹ ≠ 0),ae_add_measure_iff] at ht
  refine ⟨f,fun n => (ContinuousMap.norm_le _ zero_le_one).mpr fun σ => ?_,
    ae_of_ae_map hm.aemeasurable ht.1,ht.2⟩
  rw [Real.norm_eq_abs]
  exact hf n _

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
