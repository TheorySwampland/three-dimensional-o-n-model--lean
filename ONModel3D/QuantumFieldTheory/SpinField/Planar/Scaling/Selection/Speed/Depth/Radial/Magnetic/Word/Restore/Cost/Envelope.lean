module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost.Cover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The total number of occupied names is controlled by one geometric bill and the sum of logarithmic inward depths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical
open Product (Spot bill)
open Network.Volume (diameter)

variable {I : Type} {T : Finset (ℕ × Site)} {c t : ℝ} {b : ℕ → ℝ}
    {p : I → Spot} {d : I → ℕ}

variable [Fintype I]

theorem envelope (hb : ∀ j, 0 < b j) (hr : ∀ j, 2*b j ≤ b (j+1))
    (hc : 1 ≤ c) (ht : 4 ≤ t) (hn : ∀ w ∈ T, request p d b c t w)
    (hD : ∀ w ∈ T, b w.1 ≤ c * diameter (fun i => (p i).y) (fun i => (p i).R)) :
    (T.card:ℝ) ≤ margin c / credit c * (bill p + Real.log t * (∑ i, d i : ℕ)) := by
  have h₀ := coarse hb hr hc (fun i => (p i).start)
    (z := fun i => (p i).y) (T := shared p b c T)
    (fun _ hw => (mem_filter.mp hw).2) (fun w hw => hD w (mem_filter.mp hw).1)
  have h₁ : (∑ i, (inner p d b c t T i).card * credit c) ≤
      8*unitVolume * (Fintype.card I * Real.log (4*c) + Real.log t * (∑ i, d i : ℕ)) := by
    rw [← tally]
    refine sum_le_sum fun i _ => small (p i) ht (d i) hb hr hc
      (fun _ hw => (mem_filter.mp hw).2.2) (fun _ hw => (mem_filter.mp hw).2.1)
  rw [div_mul_eq_mul_div,le_div_iff₀ (credit_pos (zero_lt_one.trans_le hc))]
  exact ((cover_card hb hc hn).trans (add_le_add h₀ h₁)).trans
    (total hc (Nat.cast_nonneg _) (Network.Volume.nonneg ..)
      (mul_nonneg (Real.log_nonneg (by linarith only [ht])) (Nat.cast_nonneg _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end
