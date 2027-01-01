module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Kernel

/-! The actual contact point and its dual correction have the same weight at every width after repricing. -/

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

theorem contact_layer (b : End F) (j : Fin d) (z : Table.Map (Index d)) (hz : ‖z‖ ≤ K)
    (w : Fiber F u r X) (n : ℕ) :
    Balance w (fun a => (p.layer b j a z hz X r n).row.run w) := by
  refine Balance.sum (Finset.range w.val.1)
    (fun a m => (p.layer b j a z hz X r n).step m w) ?_
  intro m _
  by_cases h : IsPoint w.val m
  · simp only [PointRow.step,ite_eq_left h]
    exact point_balance w (result T b n m w) (scalar b j z n (entry m w.val))
  simp only [PointRow.step,ite_eq_right h]
  intro a a' ha
  rw [map_zero,smul_zero]

theorem contact_correction (b : End F) (j : Fin d) (z : Table.Map (Index d)) (hz : ‖z‖ ≤ K)
    (w : Fiber F u r X) :
    Balance w (fun a => (p.correction b j a z hz X r).run w) :=
  Balance.rows (fun a n => (p.layer b j a z hz X r n).row)
    (Setup.sum_fee F T K) (contact_layer p b j z hz w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
