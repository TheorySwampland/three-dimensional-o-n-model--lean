module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Walk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Total

/-! The restricted two-color vacuum is a barrier whenever at least
half of the configurations avoid a connection between the sets.
The argument applies to every residual table on the finite graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) (B S : I → Prop)

theorem below_vacuum {q : I → ℝ} (hq : 0 ≤ q) :
    vacuum g B S q ≤ Z g q := by
  rw [← Colour.total g hq]
  refine tsum_le_tsum fun n => ?_
  split
  · exact le_rfl
  exact zero_le

theorem barrier
    (h : ∀ q : I → ℝ, 0 ≤ q → q ≤ 1 → Z g q / 2 ≤ vacuum g B S q) :
    Barrier g B S (vacuum g B S) where
  measurable := measurable_vacuum g B S
  bound := fun _ hq _ => below_vacuum g B S hq
  large := fun q hq hu =>
    ((ENNReal.div_le_iff (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
      (h q hq hu)).trans_eq (mul_comm ..)
  rooted := fun _ hq _ x hx => circle g B S x hx hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
