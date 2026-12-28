module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Price

/-! Erase the field before paying a selected prefix. The continuation
is still evaluated with the original field. No stay at the field vertex
has occurred, so restoring its radius recovers that exact table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge
open scoped ENNReal

namespace Choose

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {u q : I → ℝ} {b : I} {A : I → Prop}

theorem reach_measurable (a b : I) (A : I → Prop) : Measurable fun q => reach G q a b A :=
  measurable_tested G _ _ _

omit [Fintype I] in
theorem reset (hu : ∀ i, i ≠ b → u i = 1) (q r : I → ℝ) (hr : r b = q b) :
    Function.update (u*r) b (q b) = r := by
  funext i
  by_cases h : i = b
  · rw [h,Function.update_self,hr]
  · rw [Function.update_of_ne h,Pi.mul_apply,hu i h,one_mul]

omit [Fintype I] in
theorem update_continuous (q : I → ℝ) (b : I) :
    Continuous fun r : I → ℝ => Function.update r b (q b) := by
  apply continuous_pi
  intro i
  by_cases h : i = b
  · simp only [h,Function.update_self]
    exact continuous_const
  · simp only [Function.update_of_ne h]
    exact continuous_apply _

theorem erase_bill (hq : 0 ≤ q) (hu : 0 ≤ u) (hU : u ≤ 1)
    (ht : ∀ i, i ≠ b → u i = 1) (a : I) (Z : Finset α) (f : α → ℝ)
    (A : α → I → Prop) (Q : ℝ) (z : α) {F : I → (I → ℝ) → ℝ≥0∞}
    (hm : ∀ j, Measurable (F j)) :
    bill Z f A Q G q a b z F ≤
      bill Z f A Q G (u*q) a b z (fun j r => F j (Function.update r b (q b))) := by
  refine tsum_le_tsum fun p => mul_le_mul_right ?_ _
  have he (i : I) (hi : i ∈ p.val.1) := ht i (p.property.2.2 i hi)
  have h : Measurable (fun r => F p.val.2 (Function.update r b (q b))) :=
    (hm _).comp (update_continuous q b).measurable
  refine le_trans ?_ (arrival_delete_from G hq hu hU a p.val.2 he h)
  refine arrival_mono G hq fun t _ _ hr => ?_
  rw [reset ht q _ (hr b (fun h' => p.property.2.2 b h' rfl))]

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
