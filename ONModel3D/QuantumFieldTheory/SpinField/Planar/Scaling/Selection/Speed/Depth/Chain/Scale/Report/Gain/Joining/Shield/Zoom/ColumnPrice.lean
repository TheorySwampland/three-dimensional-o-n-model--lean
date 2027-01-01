module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Column

/-! The total variation of the selected assignments costs one column per selected site. No factor depends on the remaining alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (layout layout_cost)
open Frontier.Letter.Activation (Label grade)
open Frontier.Letter.Activation.Route.Trace (State sites forget used)
open scoped Classical

variable {κ Z A : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site} {θ : Wide}

namespace Columns

variable (c : Columns A F u r θ) (I : Type) (z : Z)

theorem bound (h : Y ⊆ X) (p : ↥Y → A) :
    ‖c.source I z X Y p‖ ≤ Real.exp θ.val * ∏ i : ↥Y, ‖c.column (p i)‖ := by
  let e := (Finset.equivFin Y).symm
  rw [source,dite_eq_left h]
  refine (N.reindex_bound _ _ _).trans (le_trans
    ((layout F c.pos c.lower e).product_bound θ c.protect c.small
      (fun i => c.column (p (e i)))) ?_)
  rw [layout_cost,Equiv.prod_comp e (fun i => ‖c.column (p i)‖)]

theorem total [Fintype A] (h : Y ⊆ X) :
    ∑ p : ↥Y → A, ‖c.source I z X Y p‖ ≤
      Real.exp θ.val * (∑ a, ‖c.column a‖)^Y.card := by
  refine (sum_le_sum (fun p _ => c.bound I z h p)).trans ?_
  rw [← mul_sum,← Fintype.prod_sum (κ := fun _ : ↥Y => A)
    (fun _ a => ‖c.column a‖),prod_const,card_univ,Fintype.card_coe]

end Columns

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
