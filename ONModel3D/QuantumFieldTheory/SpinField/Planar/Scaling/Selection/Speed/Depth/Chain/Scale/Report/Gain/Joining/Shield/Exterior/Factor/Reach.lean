module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Factor.Touch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Tube.Grow

/-! A surviving switch of order m is contained in the m-step neighborhood of the initial sites and the added sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

def spread (d : ℕ) (X : Finset Site) : ℕ → Finset Site
  | 0 => X
  | m+1 => (spread d X m).biUnion (vicinity d)

theorem spread_mono (d : ℕ) (X : Finset Site) : Monotone (spread d X) := by
  refine monotone_nat_of_le_succ fun m i hi => ?_
  rw [spread]
  exact mem_biUnion.mpr ⟨i,hi,near_self d i⟩

theorem spread_sub (d : ℕ) (X : Finset Site) (m : ℕ) : X ⊆ spread d X m :=
  spread_mono d X (Nat.zero_le _)

variable {d m : ℕ} {A : Finset Site}

theorem Reached.inside (h : Reached r u Y X A) (hr : 0 < r) (he : u+u ≤ r*d)
    (hm : A.card ≤ m) : A ⊆ spread d (X ∪ Y) m := by
  have ht := h.attached hr he
  refine (show A ⊆ (X ∪ Y) ∪ A from subset_union_right).trans
    (Subset.trans ?_ (spread_mono d (X ∪ Y) hm))
  refine Tube.grow (fun n W => W ⊆ spread d (X ∪ Y) n) ht (Subset.refl _) ?_
  intro n W x hx hw
  refine insert_subset ?_ (hw.trans (spread_mono _ _ (Nat.le_succ _)))
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp hx
  rw [spread]
  exact mem_biUnion.mpr ⟨y,hw hy,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
