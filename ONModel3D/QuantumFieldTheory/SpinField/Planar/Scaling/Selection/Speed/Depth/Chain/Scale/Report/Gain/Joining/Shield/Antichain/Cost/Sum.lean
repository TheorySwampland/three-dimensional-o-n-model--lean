module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Route
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! After dividing by the current mesh size, all earlier movement contracts by at least one half. This closes the bound without multiplying each arrival by the remaining number of scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Recovery.Layer.Band.Tree (child offset)
open Translation.Placement (ancestor)
open Precision.Circuit.Roster (coreSites)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m i j N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index} {x y : Site} {U V : Finset Site} {J : Finset (Grid m)}
    (hr : ∀ j y, L.Regular j y)
    (ha : (A : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j))

set_option maxHeartbeats 800000

open Precision.Circuit.Roster (Core coreSites)
variable {H : ℝ} {D : Finset Site}
local notation "W₀" => (width m : ℝ)

theorem normalized_sum (hb : 2 ≤ W₀) (n : ℕ) :
    ∑ k ∈ range n, (W₀⁻¹)^k ≤ 2 := by
  have hb' := lt_of_lt_of_le zero_lt_two hb
  induction n with
  | zero => rw [range_zero,sum_empty]; exact zero_le_two
  | succ n ih =>
    rw [sum_range_succ',pow_zero]
    simp only [pow_succ',← mul_sum]
    have hh : W₀⁻¹ * 2 ≤ 1 := (inv_mul_le_iff₀ hb').mpr (by rw [mul_one]; exact hb)
    linarith only [hh,mul_le_mul_of_nonneg_left ih (inv_pos.mpr hb').le]

theorem head_le (n : ℕ) : unitCost A j 0 U ≤ pending A j (n+1) U := by
  rw [pending,sum_range_succ']
  exact le_add_of_nonneg_left (sum_nonneg fun _ _ => unit_nonneg _)

include hr ha in
theorem pending_step (hd : Linked H ((U ∪ sites A j).image (index 0 m)) D)
    (hb : 2 ≤ W₀) (hH : 1 ≤ H) (n : ℕ) :
    pending A (j+1) n ((U ∪ sites A j).image (index 0 m) ∪ D) + unitCost A j 0 U ≤
      pending A j (n+1) U + D.card*H*2 := by
  unfold pending
  rw [sum_range_succ']
  have hh := sum_le_sum (s := range n) (fun k _ => unit_step hr ha hd k)
  rw [sum_add_distrib,← mul_sum] at hh
  have h₀ := mul_le_mul_of_nonneg_left (normalized_sum hb n)
    (mul_nonneg (Nat.cast_nonneg D.card) (zero_le_one.trans hH))
  linarith only [hh,h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
