module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Limits.Reading

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Prediction.Square
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Joint rectangle records have bounded strong lattice representatives.
The probability norm controls mean absolute error between magnetic functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Recovery.Strong.Mesh (field)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one measurable_clip)
open Surface.Plane.Arm.Exhaust (rectangleRecord_square)
open scoped Topology

/-- A jointly measurable magnetic function can be clipped and recovered on the original lattice. -/
theorem rectangleRecord_recover_clip {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {β : ℕ → Length.Band}
    {S : LatticeFamily} {z : ℕ → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n))) (hi : Expands r)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) {v : Field 2 → ℝ}
    (hvm : Measurable[rectangleRecord μ U ⊔ rectangleRecord μ V] v)
    (hv : MemLp v 2 μ.toMeasure) :
    ∃ P : ℕ → Config → ℝ, (∀ n, Measurable (P n)) ∧ (∀ n σ, 0 ≤ P n σ ∧ P n σ ≤ 1) ∧
      Tendsto (fun n => ∫ x, |P n (π n x) - Recovery.Relay.Label.clip (v (g x))| ∂ρ) atTop (𝓝 0) := by
  have hm : Measurable[rectangleRecord μ (U ∪ V)] v :=
    hvm.mono (sup_le (rectangleRecord_mono μ subset_union_left)
      (rectangleRecord_mono μ subset_union_right)) le_rfl
  obtain ⟨p,hp,hSq⟩ := rectangleRecord_square r hi (hU.union hV) hm hv
  let P (n : ℕ) := Recovery.Relay.Label.clip ∘ p n
  have hPM (n : ℕ) : Measurable (P n) :=
    measurable_clip.comp ((hp n).mono (Recovery.Cell.information_le _) le_rfl)
  have hβ : Measurable (Recovery.Relay.Label.clip ∘ v ∘ g) :=
    measurable_clip.comp ((hm.mono (rectangleRecord_le μ (U ∪ V)) le_rfl).comp r.field.measurable)
  have hβi : Integrable (Recovery.Relay.Label.clip ∘ v ∘ g) ρ :=
    (mem_unit hβ fun x => ⟨clip_nonneg _,clip_le_one _⟩).integrable one_le_two
  have hlip : LipschitzWith 1 Recovery.Relay.Label.clip := (LipschitzWith.id.const_min (1 : ℝ)).const_max 0
  refine ⟨P,hPM,fun n σ => ⟨clip_nonneg _,clip_le_one _⟩,?_⟩
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hSq.vanishes.2
  have hPi : Integrable (P n ∘ π n) ρ :=
    (mem_unit ((hPM n).comp (r.mesh n).measurable)
      fun x => ⟨clip_nonneg _,clip_le_one _⟩).integrable one_le_two
  refine integral_mono (hPi.sub hβi).abs (hSq.vanishes.1 n).abs fun x => ?_
  simpa only [P,Function.comp_apply,Pi.sub_apply,Real.dist_eq,NNReal.coe_one,one_mul] using
    hlip.dist_le_mul (p n (π n x)) (v (g x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
