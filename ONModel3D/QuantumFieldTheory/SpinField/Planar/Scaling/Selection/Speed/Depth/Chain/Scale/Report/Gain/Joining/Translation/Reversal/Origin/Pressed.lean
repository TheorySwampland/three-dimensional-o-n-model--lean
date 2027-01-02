module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Domain

/-! Read the inverse word at a strict intermediate price. Its measurement lowers to the original board, while its forward evaluation recovers the original physical chart. -/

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
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

open Joining.Translation.Reversal.Origin (Displays onChart initial_sum)
variable {a b : Wide}
    (hA : 1 ≤ F.protect) (hu : u ≤ 1) (o : F.Tables) (y : ℝ → Table.Map F.Tone)
    (ha : η.val < b.val) (hb : b.val < θ.val)
local notation "D₀" => marked D
set_option maxHeartbeats 1100000

def pressed := ((D₀).tighten ha hb).gathered (labelledSource S v J U W t c) t

variable {K C L : ℝ}

theorem pressed_summable (h : Seed.Rows S J U W K C t) (hX : X.Nonempty)
    (hB : Seed.allowance θ (K+C) ≤ B) (hv : ‖v‖ ≤ L * ‖t‖)
    (hs : wordRate b θ B L * |t| ≤ 1/2) (ht : t ≠ 0) :
    Summable fun n => ‖t^n • ((D₀).tighten ha hb).reverse (labelledSource S v J U W t c) n‖ :=
  summable_reverse ((D₀).tighten ha hb) (D.one.trans (le_max_left B (max 1 L)))
    (labelled_bound S v J U W t c h hX ht hv (hB.trans (le_max_left ..)) (le_max_right ..)) hs

omit [Fintype A] in
theorem pressed_board (hd : D.Natural)
    (hr : Summable fun n =>
      ‖t^n • ((D₀).tighten ha hb).reverse (labelledSource S v J U W t c) n‖) :
    N.eval _ (pressed D S v J U W t c ha hb) (markedChart hA hu o y r X η b t) =
      N.eval _ ((D₀).gathered (labelledSource S v J U W t c) t)
        (markedChart hA hu o y r X η η t) := by
  rw [← marked_seed D t hA hu o y ha.le]
  exact seed_gathered ha hb (marked_closed D hd) hr _

omit [Fintype A] in
theorem pressed_chart
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥X => Space F (r/2) r {0}) ℝ}
    (hd : D.Natural) (ho : Displays θ (onChart hA hu r X η θ o y 0) O) (ht : t ≠ 0)
    (hr : Summable fun n =>
      ‖t^n • ((D₀).tighten ha hb).reverse (labelledSource S v J U W t c) n‖)
    (h₀ : η.val < a.val) (h₁ : a.val < b.val)
    (hs : Real.exp (2 * charge B 1 a b * |t|) ≤ 3/2) :
    O (fun i => W i.val (c i) + Seed.augmented J U W t i.val (c i) (t,v)) =
      N.eval _ (pressed D S v J U W t c ha hb) (predicted D hA hu o y b t) := by
  have hc := marked_closed D hd
  let f := markedChart hA hu o y r X η η 0
  obtain ⟨hp,hv⟩ := finite_equation hc f ha hb
  refine forecast_gathered ((marked D).closed_tighten (closed_natural hc) ha hb)
    hp hv ?_ hr (finite_summable hc f h₀ h₁ hb hs)
  rw [predicted_zero]
  exact initial_sum S J W v c U ho ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
