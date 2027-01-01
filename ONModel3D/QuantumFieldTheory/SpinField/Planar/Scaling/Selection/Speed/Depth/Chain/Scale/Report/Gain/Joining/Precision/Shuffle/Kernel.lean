module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Contact

/-! The complete contact kernel, including all signed corrections, is natural in the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound measurable_damp width width_step width_lower
  width_upper width_zero drop Source Channel)
open Acceleration.Support (Fiber Space)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site}
    {η θ a b : Wide} {l k m n : ℕ}
    (D : Bare F u r X η θ B)
open Acceleration.Start.Local (Row)
open Slot (price_pos)
variable {w : Fiber F u r X} {P : Wide → N (Site × Fiber F u r X)}
    {C : ℝ}
open Acceleration.Start.Contact
open Network.Flow.Room
variable {T : Tuning κ} {K c t : ℝ} {d : ℕ} {f : Key F d → ℝ → Table.Map (Index d)}
    (p : Setup F T u) (e : Plan F f K t) (hc : 1 ≤ c)

theorem contact (hw : η.val < θ.val) (r : ℝ) (X : Finset Site) :
    (e.bare p hc hw r X).Natural := by
  intro a b _ h _ j w
  change reprice F u r X Site h ((e.rows p hc r X b j).run w) =
    damp F (b.val-a.val) w.val • (e.rows p hc r X a j).run w
  rw [e.rows_run,e.rows_run,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (contact_correction p i.1 i.2 ((e.series i).z j) ((e.series i).bound j) w).reduce
    hc (Row.depth w) a b h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
