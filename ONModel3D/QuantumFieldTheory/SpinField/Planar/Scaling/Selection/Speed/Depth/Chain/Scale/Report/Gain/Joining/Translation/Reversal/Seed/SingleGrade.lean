module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SingleRow

/-! The inverse response to one word cannot activate more sites than its order. It uses at most that many exterior labels as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}
open Route.Trace (used)
open Real (exp)
variable [Fintype I] [DecidableEq I] [Fintype Z]
    {B K : ℝ} (P : Kernels I Z F u r V η θ B C K)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    {n : ℕ} (hy : Y ⊆ X) (hx : X ⊆ V) (w : ↥Y → A)
local notation "D₀" => Record.tighten (record P) ha hb

omit [MeasurableSpace A] [Nonempty A]

include hy hx in
omit [Fintype A] in
theorem single_grade (n : ℕ) :
    (D₀).activation (singleRow b₀ I z V Y w) tracked measurable_tracked X n ∈ grade (D₀).used n := by
  suffices (D₀).activation (singleRow b₀ I z V Y w) tracked measurable_tracked X n ∈
      grade (D₀).used (0+n) by simpa only [Nat.zero_add] using this
  refine (D₀).activated_grade _ _ measurable_tracked (fun l => ?_) _ _
  rw [singleRow]
  split
  · exact b₀.graded I z (hy.trans hx) w _
  exact (grade _ _).zero_mem

include hy hx in
omit [Fintype A] in
theorem single_order (hn : n < X.card) :
    (D₀).activation (singleRow b₀ I z V Y w) tracked measurable_tracked X n = 0 := by
  refine (D₀).activated_order _ tracked measurable_tracked
    ((Route.Trace.domain P).tighten ha hb |>.operation_local n) (fun l => ?_) hn
  rw [singleRow]
  split
  · rename_i he
    intro f hf
    exact b₀.support I z (hy.trans hx) w f fun y h => hf y (by
      change (Route.Trace.sites y ∩ V).card ≤ l
      rw [h,he])
  exact (grade _ _).zero_mem

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
