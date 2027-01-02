module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Analytic.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SingleCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Assigned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Shift
import Mathlib.Tactic.Positivity

/-! For one assigned word remove exactly the degree of the visited set. The disk and rate use the bound on the whole registered word basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk

open Filter Finset Metric Network Network.Flow
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Scalar (Hull embed embed_norm)
open Acceleration.Support (Space Fiber)
open scoped Classical Topology

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x y : ℝ → E} {s C K : ℝ}

set_option maxHeartbeats 1000000

open Translation (Tilt)
open Translation.Interior.Leading (peel)
open Activation.Record (row unmarkedGraph wordSlope wordCharge wordCost singleRow)
open Shield.Zoom (Columns)
open Real (exp)
open Acceleration.Support (unit)

variable {A I Z κ : Type} [Fintype A] [MeasurableSpace A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {η θ a : Wide} {u r B C₁ K₁ : ℝ}
    (T : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r T.zone η θ B C₁ K₁)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    (d : Record.Crops (record P) tracked (Label.start z,∅,unit F u r T.zone))
    {Y W U : Finset Site} {D R t : ℝ}

local notation "D₀" => Record.tighten (record P) ha hb

def growth : ℝ := (D₀).majorant (wordCost b₀)^2

def basis (W Y : Finset Site) (w : ↥Y → A) : ℕ → N (State I Z F u r T.zone) :=
  (D₀).activation (singleRow b₀ I z T.zone Y w) tracked measurable_tracked W

local notation "L₀" => growth T b₀ P ha hb
local notation "v₀" => basis T b₀ z P ha hb

theorem growth_one : 1 ≤ L₀ :=
  one_le_pow₀ ((D₀).majorant_one (show 1 ≤ wordCost b₀ from le_max_left ..))

include d in
theorem response (hW : W ⊆ T.zone) (hY : Y ⊆ W) (w : ↥Y → A)
    (ht : L₀ * |t| ≤ 1/2) :
    HasSum (fun j => t^j • v₀ W Y w j) (t^W.card • peel (v₀ W Y w) W.card t) := by
  have hp : ∀ j, ‖v₀ W Y w j‖ ≤ exp θ.val * L₀^j :=
    Record.single_price b₀ I z P ha hb hY hW w d
  have hl := zero_le_one.trans (growth_one T b₀ P ha hb)
  have hu : Summable (fun j => t^j • v₀ W Y w j) := by
    simpa only [zero_add] using
      (Translation.Interior.Leading.summable (Real.exp_pos _).le hl hp ht 0).1
  have h₀ := Translation.Interior.Leading.original (Real.exp_pos _).le hl hp ht
    (m := W.card) (fun _ hj => Record.single_order b₀ I z P ha hb hY hW w hj)
  exact h₀ ▸ hu.hasSum

include d in
theorem continued (hW : W ⊆ T.zone) (hY : Y ⊆ W) (w : ↥Y → A)
    (hs : 0 < s) (ht : s*L₀ ≤ 1/2) :
    Admits s (2*(exp θ.val * L₀^W.card)) (peel (v₀ W Y w) W.card) := by
  have hp : ∀ j, ‖v₀ W Y w j‖ ≤ exp θ.val * L₀^j :=
    Record.single_price b₀ I z P ha hb hY hW w d
  have hl := zero_le_one.trans (growth_one T b₀ P ha hb)
  refine Admits.series (v := fun j => v₀ W Y w (W.card+j)) (by positivity) hl
    (fun j => (hp _).trans_eq ?_) ht ?_
  · rw [pow_add,mul_assoc]
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℝ) hs)] with x hx
  have hu : L₀ * |x| ≤ 1/2 := by
    rw [mul_comm,← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp hx).le hl).trans ht
  exact (Translation.Interior.Leading.summable (Real.exp_pos _).le hl hp hu W.card).1.hasSum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy.Disk
end
