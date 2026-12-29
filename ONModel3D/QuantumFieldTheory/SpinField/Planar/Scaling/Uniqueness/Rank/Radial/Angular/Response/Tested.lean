module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The testing relation records both integrability statements so that
it passes to the whole algebraic span, along an arbitrary filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Filter MeasureTheory
open scoped Topology
namespace Response

variable {X : Type} [MeasurableSpace X] {ι : Type*} {l : Filter ι}
    {μ : Measure X} {F : ι → X → ℝ} {f w : X → ℝ}

structure Tested (l : Filter ι) (μ : Measure X) (F : ι → X → ℝ) (f w : X → ℝ) : Prop where
  integrable : Integrable (fun x => f x * w x) μ
  eventual : ∀ᶠ i in l, Integrable (fun x => F i x * w x) μ
  limit : Tendsto (fun i => ∫ x, F i x * w x ∂μ) l (𝓝 (∫ x, f x * w x ∂μ))

namespace Tested

theorem zero : Tested l μ F f 0 := by
  constructor <;> simp
  exact tendsto_const_nhds

theorem add {v : X → ℝ} (h : Tested l μ F f w) (k : Tested l μ F f v) :
    Tested l μ F f (w + v) := by
  constructor
  · simp only [Pi.add_apply,mul_add]
    exact h.integrable.add k.integrable
  · filter_upwards [h.eventual,k.eventual] with i hi ki
    simp only [Pi.add_apply,mul_add]
    exact hi.add ki
  simp only [Pi.add_apply,mul_add,integral_add h.integrable k.integrable]
  refine (h.limit.add k.limit).congr' ?_
  filter_upwards [h.eventual,k.eventual] with i hi ki
  exact (integral_add hi ki).symm

theorem smul (c : ℝ) (h : Tested l μ F f w) : Tested l μ F f (c • w) := by
  constructor
  · simp only [Pi.smul_apply,mul_smul_comm]
    exact h.integrable.smul c
  · filter_upwards [h.eventual] with i hi
    simp only [Pi.smul_apply,mul_smul_comm]
    exact hi.smul c
  simp only [Pi.smul_apply,mul_smul_comm,integral_smul]
  exact h.limit.const_smul c

theorem span {S : Set (X → ℝ)} (h : ∀ w ∈ S, Tested l μ F f w)
    (hw : w ∈ Submodule.span ℝ S) : Tested l μ F f w := by
  induction hw using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => exact zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c _ _ ha => exact ha.smul c

end Tested

end Response

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
