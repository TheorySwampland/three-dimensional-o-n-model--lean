module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Support.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Drop
import Mathlib.Tactic.Linarith

/-! The fixed-domain comparison of the intrinsic and local prices has a finite cost even when diagrams contain arbitrarily many legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc

open Network Network.Flow Finset Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ}
    {η a : Wide} {r u c : ℝ} {X : Finset Site}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Volume (unitVolume)
open QFTInfra.Foundation (radius)

def extent (r : ℝ) (X : Finset Site) := 4 * (1 + ∑ x ∈ X, ‖r • embed x‖)

theorem extent_le (r : ℝ) (X : Finset Site) : 2 ≤ extent r X := by
  have h := sum_nonneg (s := X) fun x _ => norm_nonneg (r • embed x)
  unfold extent
  linarith only [h]

theorem diameter (hf : 1 ≤ G.protect) (hu : u ≤ 1) (w : Fiber G u r X) :
    breadth G.ratio.val w.val.2 ≤ extent r X := by
  have h (i : Fin w.val.1) : ‖(w.val.2 i).center‖ ≤ 1 + ∑ x ∈ X, ‖r • embed x‖ := by
    obtain ⟨x,hx,hx'⟩ := w.property.2.2 i
    have hp := mul_nonneg (zero_le_one.trans hf) ((w.val.2 i).last_pos G.ratio_ge).le
    refine (norm_le_norm_sub_add _ (r • embed x)).trans (add_le_add ?_ ?_)
    · exact (le_add_of_nonneg_right hp).trans (hx'.le.trans hu)
    exact single_le_sum (fun y _ => norm_nonneg (r • embed y)) hx
  refine breadth_le (zero_le_two.trans (extent_le r X)) (fun i => ?_) (fun i j => ?_)
  · obtain ⟨x,hx,hx'⟩ := w.property.2.2 i
    have ht := le_mul_of_one_le_left ((w.val.2 i).last_pos G.ratio_ge).le hf
    exact ht.trans ((le_add_of_nonneg_left (norm_nonneg ((w.val.2 i).center - r • embed x))).trans
      (hx'.le.trans (hu.trans (one_le_two.trans (extent_le ..)))))
  refine (Current.Multiple.radius_le_norm _).trans ?_
  unfold extent
  linarith only [h i,h j,norm_sub_le (w.val.2 i).center (w.val.2 j).center]

def overhead (G : Frame κ) (r : ℝ) (X : Finset Site) :=
  gapRate G.ratio.val * (X.card * (8*unitVolume) * Real.log (extent r X / 2))

theorem expense_le (hf : 1 ≤ G.protect) (hu : u ≤ 1) (w : Fiber G u r X) :
    expense G.ratio.val w.val.2 ≤ Slot.size G w.val + overhead G r X := by
  have hi (i : Fin w.val.1) : ∃ x ∈ X,
      radius ((w.val.2 i).center - r • embed x) ≤ 2 := by
    obtain ⟨x,hx,hx'⟩ := w.property.2.2 i
    refine ⟨x,hx,(Current.Multiple.radius_le_norm _).trans ?_⟩
    linarith only [hu,hx',mul_pos (one_pos.trans_le hf) ((w.val.2 i).last_pos G.ratio_ge)]
  have hg : gaps w.val.2 (breadth G.ratio.val w.val.2) ≤
      gaps w.val.2 2 + X.card * (8*unitVolume) * Real.log (extent r X / 2) :=
    (omega_mono (fun i => (w.val.2 i).first_pos) (diameter hf hu w)).trans
      (Acceleration.Support.omega_cover (fun i => (w.val.2 i).first_pos) hi two_pos (extent_le ..))
  rw [expense,Slot.size,overhead,Fintype.card_fin]
  linarith only [mul_le_mul_of_nonneg_left hg (gapRate_pos G.ratio.val).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Arc
end
