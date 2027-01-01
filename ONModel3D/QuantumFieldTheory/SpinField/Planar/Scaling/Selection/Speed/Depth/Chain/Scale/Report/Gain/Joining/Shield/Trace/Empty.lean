module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Bulk

/-! Leg kernels vanish on the empty graph. Bulk kernels vanish when the registration region is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare Mark)

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {u r B C K : ℝ} {X Y : Finset Site} {η θ a d : Wide}
open Acceleration.Start.Local (Row budget budget_nonneg region site)
open Acceleration.Start.Contact (PointRow length_le)
open Acceleration.Start.Transfer
open scoped NNReal

def Silent (R : Row F u r X B) := ∀ w : Fiber F u r X, w.val.1 = 0 → R.run w = 0

theorem Silent.point (P : PointRow F u r X B) : Silent P.row := by
  intro w hw
  change P.all w = 0
  rw [PointRow.all,hw,range_zero,sum_empty]

theorem Silent.enlarge {P : Row F u r X B} {h : B ≤ C} (hp : Silent P) :
    Silent (P.enlarge h) := hp

theorem Silent.discount {P : Row F u r X B} {h : 1 ≤ C} (hp : Silent P) :
    Silent (P.discount h) := by
  intro w hw
  simp only [Row.discount,hp w hw,map_zero]

theorem Silent.sum {ι : Type} [Countable ι] {c : ι → ℝ} {P : ∀ i, Row F u r X (c i)}
    {h : HasSum c C} (hp : ∀ i, Silent (P i)) : Silent (Row.sum P h) := by
  intro w hw
  simp only [Row.sum,fun i => hp i w hw,tsum_zero]

theorem Silent.total {ι : Type} [Fintype ι] {c : ι → ℝ} {P : ∀ i, Row F u r X (c i)}
    (hp : ∀ i, Silent (P i)) : Silent (Row.total P) :=
  Silent.sum (h := hasSum_fintype c) hp

def SilentAt (D : Bare F u r X η θ B) :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j (w : Fiber F u r X), w.val.1 = 0 →
    D.run a j w = 0

theorem SilentAt.add {D : Bare F u r X η θ B} {E : Bare F u r X η θ C}
    (hd : SilentAt D) (he : SilentAt E) : SilentAt (D.add E) := by
  intro a ha hb j w hw
  simp only [Bare.add,hd a ha hb j w hw,he a ha hb j w hw,add_zero]

open Network.Volume (Space)

variable {T : Tuning κ} {b t : ℝ} {E : Set (Flow.Family × Space)}
    {x : ℝ → Kernel} {s : ℝ≥0}

theorem silent_bulk (hb : Bulk.Size F u r b) (hE : MeasurableSet E)
    (e : Bulk.Expansion x K s t) (hs : 0 < s) (h : ∀ y, Bulk.Law F T u r b η (x y))
    (hw : η.val < θ.val) (hK : 1 ≤ K) :
    SilentAt (Bulk.bare hb (measured r ∅ hE) e hs h hw hK X) := by
  intro a ha _ j w _
  apply N.ext
  intro f
  rw [Bulk.kernel_eval hb (measured r ∅ hE) e hs h hw hK ha]
  simp [cropped,region]

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
