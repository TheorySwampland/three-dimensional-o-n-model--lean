module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Volume.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.State
import Mathlib.Tactic.Linarith

/-! All the tests in the fused block stay outside the doubled spectator
radii. Their compact supports may overlap within each placed block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open MeasureTheory Network Network.Flow Finset Critical
open QFTInfra.Foundation (Point radius)
open Chain.Scale.Report.Gain.Joining
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Placement (Layout)
open Stress.Multiple.Expansion.Window (Block placeTest_support)
open Shield.Spectator.Placed (Avoid)
open Precision.Visit (vacant vacant_compact)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v q : ℝ} {n : ℕ}
    {L : Layout F u v n} {D : Set Item}

private theorem joined (P : RealTest → Prop) (a b : Block)
    (ha : ∀ j, P (a.f j)) (hb : ∀ j, P (b.f j)) : ∀ j, P ((a.join b).f j) := by
  intro i
  change Fin (a.n+b.n) at i
  cases i using Fin.addCases with
  | left i => simpa only [Block.join,Fin.append_left] using ha i
  | right i => simpa only [Block.join,Fin.append_right] using hb i

private theorem all_fused (P : RealTest → Prop) (a : Fin n → Block)
    (h : ∀ i j, P ((a i).f j)) :
    ∀ j, P ((Initial.Window.fused Precision.Visit.vacant a).f j) := by
  induction n with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    rw [Initial.Window.fused]
    exact joined P _ _ (h 0) (ih (Fin.tail a) fun i => h i.succ)

theorem window_far (hF : Fit F) (g : Initial.Layout F u q) (hl : Avoid L D)
    (d : ℝ) (p : Fin n → Initial.Polynomial q) :
    let b := Initial.Window.fused Precision.Visit.vacant
      (fun i => (Initial.Window.block (p i)).place d (L.scale i) (L.center i))
    b.compact ∧ ∀ j, ∀ y ∈ tsupport ⇑(b.f j), ∀ a ∈ D,
      2 * a.last F.ratio.val ≤ radius (y-a.center) := by
  let w := fun i => (Initial.Window.block (p i)).place d (L.scale i) (L.center i)
  have hc (i) : (w i).compact := (Initial.Window.compact (p i)).place d (L.scale i) (L.center i)
  refine ⟨Initial.Window.fused_compact vacant_compact hc,?_⟩
  refine all_fused (fun f => ∀ y ∈ tsupport ⇑f, ∀ a ∈ D,
    2 * a.last F.ratio.val ≤ radius (y-a.center)) w ?_
  intro i j y hy a ha
  have hq : q ≤ u := (le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans g.protect) g.pos.le)).trans g.room.le
  have hr : ‖y-L.center i‖ ≤ (L.scale i).val*u := by
    obtain ⟨z,hz,rfl⟩ := placeTest_support d (L.scale i) (L.center i)
      (Initial.Window.compact (p i) j) hy
    rw [add_sub_cancel_right,norm_smul,Real.norm_of_nonneg (L.scale i).property.le]
    have hz' := Metric.mem_closedBall.mp ((p i).support ((p i).color j) hz)
    rw [dist_zero_right] at hz'
    exact mul_le_mul_of_nonneg_left (hz'.trans hq) (L.scale i).property.le
  have ht := norm_sub_le_norm_sub_add_norm_sub a.center y (L.center i)
  rw [norm_sub_rev a.center y] at ht
  refine le_trans ?_ (Current.Multiple.norm_le_radius _)
  linarith only [ht,hr,hl a ha i,
    mul_le_mul_of_nonneg_right (Mark.Book.bound hF) (Item.last_pos F.ratio_ge a).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
