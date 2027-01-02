module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Union.Dual

/-! Gluing the two painted laws is exactly testing the pair of bare observations, restricted to valid individual tags. The equality holds for all test functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive

open Finset Filter Network Network.Flow MeasureTheory
open Mark.Tree (nodes)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Space Fiber)
open Acceleration.Start (Channel damp price_damp width_lower width_upper)
open Precision.Circuit.Board (RoomFor)
open Shield.Frontier.Letter.Activation (Record)
open Shield.Frontier.Letter.Activation.Record (marked marked_closed)
open Slot (price price_pos)
open Precision.Seed (Bare Mark)
open scoped Classical Topology
variable {κ : Type} {F : Frame κ} {u v r B C : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide} {n i j k l : ℕ}
    (h : RoomFor r u u u X Y (X ∪ Y)) (D : Bare F u r X η θ B) (E : Bare F u r Y η θ C)
    {K : ℝ} (R : Bare F u r (X ∪ Y) η θ K)
local notation "A₁" => Mark F u r X
local notation "A₂" => Mark F u r Y
set_option maxHeartbeats 500000
open Shield.Frontier.Letter.Activation.Route
open Shield.Frontier.Letter.Activation.Route.Trace (State tracked measurable_tracked erase)
local notation "B₁" => State Empty Unit F u r X
local notation "B₂" => State Empty Unit F u r Y
local notation "B₀" => State Empty Unit F u r (Trace.combinedSet X Y)
variable {h D E R}

theorem dual_pair (h : RoomFor r u u u X Y (X ∪ Y))
    (a : Wide) (f : Table.Map B₀) (P : N A₁) (Q : N A₂) :
    N.eval _ (N.product (paint P) (paint Q)) (Trace.dual h a f) =
      N.eval _ (N.product P Q) (both h a (narrow f)) := by
  rw [N.eval_product,paint_eval,N.eval_product]
  refine congrArg (N.eval _ P) (Table.ext fun w => ?_)
  rw [narrow_apply,N.average_apply,N.average_apply,paint_eval,← smul_eq_mul,← map_smul]
  refine congrArg (N.eval _ Q) (Table.ext fun z => ?_)
  have hs (c : ℝ) (g : Table.Map A₂) : (c • g) z = c * g z := rfl
  rw [hs,narrow_apply,N.slice_apply,N.slice_apply,Trace.dual_apply,both_apply,narrow_apply]
  by_cases hw : w.1 ⊆ X
  · by_cases hz : z.1 ⊆ Y
    · rw [ite_eq_left hw,ite_eq_left hz,ite_eq_left ⟨hw,hz⟩,ite_eq_left (union_subset_union hw hz),
        one_mul,one_mul,one_mul]
      have he : Trace.assemble h (blank w,blank z) =
          blank (w.1 ∪ z.1,h.joined (w.2,z.2)) := by
        simp only [Trace.assemble,blank,tracked,Trace.sites,inter_eq_left.mpr hw,inter_eq_left.mpr hz]
      rw [he]
      rfl
    simp [hz]
  simp [hw]

theorem paint_fst (h : RoomFor r u u u X Y (X ∪ Y))
    (w : B₁) (z : B₂) : Trace.assemble h (blank (erase w),z) = Trace.assemble h (w,z) := by
  refine Prod.ext (blank_unique w.1) (Prod.ext ?_ rfl)
  exact congrArg (· ∪ tracked z) (inter_eq_left.mpr (erase_le w))

theorem paint_snd (h : RoomFor r u u u X Y (X ∪ Y))
    (w : B₁) (z : B₂) : Trace.assemble h (w,blank (erase z)) = Trace.assemble h (w,z) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact congrArg (tracked w ∪ ·) (inter_eq_left.mpr (erase_le z))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Passive
end
