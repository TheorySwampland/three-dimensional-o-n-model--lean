module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Ratio

/-! The inward bound applies to the part of the mismatch left
after subtracting the original bad event. Each square root is
charged exactly once, independently of the nesting depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open Finset MeasureTheory Forest
open scoped Classical

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X A H : ι → Ω → ℝ} {a b κ : ℝ}

def excess (X A : ι → Ω → ℝ) (i : ι) (ω : Ω) := max (X i ω - A i ω) 0

theorem excess_test (hx : ∀ i, UnitTest (X i)) (ha : ∀ i, UnitTest (A i)) (i : ι) :
    UnitTest (excess X A i) :=
  ⟨((hx i).measurable.sub (ha i).measurable).max measurable_const, fun _ => le_max_right _ _,
    fun ω => max_le ((sub_le_self _ ((ha i).nonneg ω)).trans ((hx i).upper ω)) zero_le_one⟩

theorem mismatch [IsProbabilityMeasure μ] (hx : ∀ i, UnitTest (X i))
    (hA : ∀ i, UnitTest (A i)) (hH : ∀ i, UnitTest (H i))
    (hk : 0 < κ) (hl : ∀ i ω, κ ≤ H i ω) (ha : 0 < a) (hb : 0 < b)
    {level : ι → ℕ} (hr : Inward μ (ratio (excess X A) H) level)
    (hu : Moment μ A (a^2)) (hv : Moment μ H (b^4)) :
    Moment μ X (a+b) := by
  have ht := excess_test hx hA
  refine combine ha hb hA ht hx ?_ hu (recover ht hH hk hl (pow_pos hb 2) hr ?_)
  · intro i ω
    rw [add_comm,← sub_le_iff_le_add]
    exact le_max_left _ _
  · rw [← pow_mul]
    exact hv

theorem Moment.mono {a b : ℝ} (h : Moment μ X a) (ha : 0 ≤ a) (hab : a ≤ b) : Moment μ X b :=
  fun s => (h s).trans (pow_le_pow_left₀ ha hab _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
