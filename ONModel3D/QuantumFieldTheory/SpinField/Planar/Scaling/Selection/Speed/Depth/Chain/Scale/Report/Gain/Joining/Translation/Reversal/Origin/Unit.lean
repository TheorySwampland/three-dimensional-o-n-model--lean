module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Quiet

/-! The empty measured activation is a unit also after the inverse series has been evaluated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r ∅ η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥(∅ : Finset Site) → A)


open Acceleration.Support (Layout point unit)
open Activation.Route.Trace (Quiet reverse_zero)
set_option maxHeartbeats 1000000

omit [Fintype A] in
theorem null_summable (hq : Quiet (marked D) (nullMark F u r)) :
    Summable fun n => ‖t^n • Seed.project F u r ∅
      ((marked D).reverse (labelledSource S v J U W t c) n)‖ := by
  refine summable_of_ne_finset_zero (s := {0}) ?_
  intro n hn
  rw [null_row D S v J U W t c hq,ite_eq_right (fun e => hn (mem_singleton.mpr e)),norm_zero]

omit [Fintype A] in
theorem null_activity (hq : Quiet (marked D) (nullMark F u r)) (ht : t ≠ 0) :
    Seed.activity D S J U W t v c = point η (unit F u r ∅) := by
  rw [labelled_activity D S v J U W t c ht,tsum_eq_single 0]
  · rw [null_row D S v J U W t c hq,ite_eq_left rfl]
  intro i hi
  rw [null_row D S v J U W t c hq,ite_eq_right hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
