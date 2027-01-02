module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Reading
import Mathlib.Tactic.Ring

/-! Pair the full reported correction with a test at each tagged endpoint, retaining the real exterior value at precisely that tag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open Finset
open scoped NNReal Classical

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable {I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    (A : Seam.Full e s hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)

variable {X V Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
set_option maxHeartbeats 800000

open Contact (drive scalar coefficient)
open Local (Row)

omit [Nonempty κ] in
theorem correction_read (δ : ℝ) (a : Wide) (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (V : Site → Values)
    (hP : ∀ y, Slot.price G a.val y.2.val * P y =
      Transfer.amount c y.2.val * V y.1 y.2.val)
    (hs : Contact.Setup G T u) (hc : 1 ≤ c)
    (e : Acceleration.Start.Local.Repricing F G c a₀ o g x y) (M : Motor F T d o)
    (v : ℝ → Fin d → ℝ) (i : Contact.Key G d) (t : ℝ)
    (hv : ∀ n j, drive M e v i t (n,j,i.2) =
      v t i.2 * (Contact.coefficient M (Contact.move e.ends i.1)).form (Contact.raw F o a₀ x t) (n,j,i.2)) :
    Slot.price G a.val w.val * N.eval _
      (((correction δ hs i.1 i.2 a (drive M e v i t) le_rfl X r).discount hc).run w) P =
      Transfer.amount c w.val * Contact.exterior M (Contact.raw F o a₀ x t) V (v t)
        (Contact.move e.ends i.1) i.2 (fun m => atPoint δ m w) w.val := by
  change Slot.price G a.val w.val * N.eval _
    ((correction δ hs i.1 i.2 a (drive M e v i t) le_rfl X r).run w)
      (Row.testAt hc (Row.depth w) P) = _
  rw [correction_eval,Contact.exterior,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  split
  · rename_i hm
    have hh := hs.depth i.1 n w hm
    have ho := (hs.support i.1 n w hm w.property).2.1
    rw [Contact.factor,← mul_assoc,mul_div_cancel₀ _ (Slot.price_pos ..).ne',
      Row.testAt_apply,hh,Nat.add_sub_cancel_left]
    let y' := (atPoint δ m w,(Contact.result T i.1 n m w).2)
    change Contact.scalar i.1 i.2 (drive M e v i t) n (Contact.entry m w.val) *
      Slot.price G a.val y'.2.val * ((c⁻¹)^n * P y') = _
    rw [mul_mul_mul_comm,hP,mul_assoc]
    rw [Row.depth,Row.depth,ho] at hh
    have hq : (c⁻¹)^n * (Transfer.amount c y'.2.val * V y'.1 y'.2.val) =
        Transfer.amount c w.val * V y'.1 y'.2.val := by
      simp only [y',ho]
      exact Acceleration.Start.Local.new_marks e.positive _ hh
    rw [hq]
    simp only [y',ho]
    rw [Contact.scalar_move e.period e.long e.ends,Contact.scalar,hv,
      Contact.output_move e.period e.long e.ends]
    ring
  rw [mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
