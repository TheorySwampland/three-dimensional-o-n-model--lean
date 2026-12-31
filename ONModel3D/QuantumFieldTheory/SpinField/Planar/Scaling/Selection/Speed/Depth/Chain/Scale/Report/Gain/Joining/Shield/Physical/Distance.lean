module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Deviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An upper likelihood bound on one side gives a two-sided
variation estimate on the reported table by normalization.
This estimate is uniform in the number of possible joint records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics
open Raw (Weight)

namespace Physical

variable {W X : Type} [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {Λ : Finset Site}
    {w v : Weight Λ W} [IsProbabilityMeasure w.law] [IsProbabilityMeasure v.law]
    {C : ℝ}

theorem deviation_cost (hC : 1 ≤ C)
    (h : ∀ f : Pattern 2 Λ × W → ℝ, Bounded f →
      (∫ x, f x ∂w.law) ≤ C * ∫ x, f x ∂v.law)
    (r : W → X) :
    ∑ x, |atom w r x - atom v r x| ≤ 2 * (C-1) := by
  have ha (x : X) : atom w r x ≤ C * atom v r x := by
    let g := fun z : X => if z = x then (1:ℝ) else 0
    have hm : Measurable (fun z : Pattern 2 Λ × W => g (r z.2)) :=
      (measurable_of_finite (g ∘ r)).comp measurable_snd
    have hb := h _ ⟨hm,fun _ => by unfold g; split <;> norm_num,
      fun _ => by unfold g; split <;> norm_num⟩
    rw [evaluate w r g,evaluate v r g] at hb
    simpa only [g,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using hb
  have hw : ∑ x, atom w r x = 1 := by simpa using (evaluate w r (fun _ => 1)).symm
  have hv : ∑ x, atom v r x = 1 := by simpa using (evaluate v r (fun _ => 1)).symm
  calc
    _ ≤ ∑ x, ((C * atom v r x - atom w r x) + (C-1)*atom v r x) := by
      refine sum_le_sum fun x _ => ?_
      have hu := mul_nonneg (sub_nonneg.mpr hC) ((display v r).nonneg x)
      rw [abs_le]
      constructor <;> linarith only [hu,ha x]
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,hw,hv]
      ring

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
