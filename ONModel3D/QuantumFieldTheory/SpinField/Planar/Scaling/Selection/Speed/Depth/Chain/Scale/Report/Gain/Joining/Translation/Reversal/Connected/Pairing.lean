module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Equality

/-! The identity rotation is exactly equivalence on tests symmetric in the nodes after restoring the price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed

open Finset Network Network.Flow Acceleration Acceleration.Start
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Calibration.Symmetry.Cube (item)
open Support (Fiber)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {η θ : Wide}
    {X : Finset Site} {g : Group3}
    {D E : Insertion F u r X η θ B} {n k l : ℕ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)
    {w : V} {x : ℕ → N (Token F u r X)} {t : ℝ}
set_option maxHeartbeats 500000

theorem polarity_id (p : Flow.Family) : polarity (1 : Group3).2 p = 1 := by
  rw [polarity]
  exact prod_eq_one fun _ _ => by split <;> rfl

theorem item_id (s : Finset Item) : s.image (item 1) = s := by
  rw [show item 1 = id from funext Calibration.Symmetry.Cube.item_one,image_id]

theorem site_id (i : Site) : site (1 : Group3).1 i = i := by
  change site 1 i = _
  rw [map_one]
  rfl

theorem support_id (X : Finset Site) : X.image (site (1 : Group3).1) = X := by
  exact (Finset.image_congr (g := id) fun i _ => site_id i).trans Finset.image_id

theorem paired_self (θ : Wide) (x : Support.Space F u r X) : Paired θ 1 x x := by
  refine paired_iff.mpr fun f g he => congrArg _ (Table.ext fun w => ?_)
  have ht := he w w (item_id _)
  rw [polarity_id,one_mul] at ht
  exact mul_left_cancel₀ (Slot.price_pos ..).ne' ht

theorem paired_same {x y : Support.Space F u r X} (h : Paired θ 1 x y) :
    Translation.Reversal.Direct.Stack.Same θ x y := by
  intro f hf
  refine paired_iff.mp h _ _ fun p q hp => ?_
  rw [polarity_id,one_mul]
  exact hf _ _ ((item_id _).symm.trans hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Seed
end
