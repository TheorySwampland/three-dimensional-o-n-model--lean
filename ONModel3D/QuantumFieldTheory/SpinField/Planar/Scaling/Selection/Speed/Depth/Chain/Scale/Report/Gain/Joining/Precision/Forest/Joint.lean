module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Entry
import Mathlib.Tactic.Linarith

/-! Evaluate a finite sensor test against a tensor of supported
graph measures. The price in each input space is taken in its own
coordinates. No compatibility condition is imposed within a tree
beyond the original marked geometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Flow Network.Diagram
open Acceleration.Support (Fiber)
open UniqueCFT.Report (Law)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s L K : ℝ} {n : ℕ}
    {P : Fin n → Finset Site} {Y : Finset Site} {η : Wide}
    {Ω I Z : Type*} [MeasurableSpace Ω] [Fintype I] [DecidableEq I] [Fintype Z]
    {μ : Measure Ω} {T : Layout Volume.Space Ω}
    (A : Acceleration.Support.Layout F u v r s P Y)

theorem joint_bound (w : ∀ i, Fiber F u r (P i))
    (X : ∀ i, Branch (form (kinds (A.family w i))) → Ω → ℝ)
    (h : Control F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val)) (hu : u ≤ 2)
    (hl : Second μ T.leg) (hg : Second μ T.gap)
    (ht : ∀ i, Tree T μ F.protect F.ratio.val L F.cost K (markPrice F.ratio.val)
      (η.val*gapRate F.ratio.val) (picture (A.family w i)) (absolute (X i)))
    (hi : Integrable (∏ i, reading F.protect F.ratio.val (picture (A.family w i))
      (absolute (X i)) none) μ)
    (Q : Ω → I → Law Z) (J : Finset I) (z : I → Z) {g : (I → Z) → ℝ}
    (hf : ∀ v, |g v| ≤ 1) :
    |entry μ F.protect F.ratio.val Finset.univ (A.family w) X Q J z g| ≤
      totalPrice F u r P η w := by
  have hA := zero_le_one.trans h.outer.le
  have hL : L ≤ F.protect := by linarith only [h.radius,h.margin]
  have he := entry_le (X := fun i => X i) (w := A.family w) (S := Finset.univ)
    (D := fun i => (A.scale i).val*2) h η.nonneg hl hg
    (fun i _ => registration A w hA hL hu i) (separated A w hA h.margin)
    (fun i _ => ht i) hi Q J z hf
  refine he.trans_eq (Finset.prod_congr rfl fun i _ => ?_)
  exact price_place F η.val (A.center i) (A.scale i) (w i).val

def terminalRead {f : (∀ i, Fiber F u r (P i)) → ℝ} (hf : Measurable f)
    (hb : ∀ y, |f y| ≤ totalPrice F u r P η y) : Read (totalPrice F u r P η) where
  value := f
  positive := totalPrice_pos
  measurable := hf.div measurable_totalPrice
  bound := hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
