module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Choose
import Mathlib.Tactic.Linarith

/-! The selected time also aligns both principal disk boundaries.
Only the auxiliary disk radii, not the time, are fixed in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence

open Set Metric Real
open Exact (multiplier piece)
open Dome (origin radius)
open Twist.Fan (point angle width)
open Cell (envelope chartRadius)
open Refined.Clearance (Family)
open Refined.Dyadic (Original Spaced step)
open Refined.Piece (Edge edge)

variable {p q t u κ s a r : ℝ} {k N j n : ℕ} {z e : ℂ}
    {i : ℂ × ℝ} {b : Bool}

local notation "w" => Fan.width k N
local notation "e₀" => point (angle k N j)
local notation "R₀" => multiplier t
local notation "C₀" => origin q span w u t e₀
local notation "r₀" => radius span w u t
local notation "O" => ball C₀ r₀
local notation "A" => ball C₀ (r₀+u/256)
local notation "E" => piece k p q N j true b t
local notation "K" => support k N p q u t κ j
local notation "I₀" => Ioo (1:ℝ) 2

open Filter

variable {m : ℕ}
local notation "W" => support k N p q u t κ 0

namespace Prepared

variable (g : Prepared k N p q u t κ a m)
include g

theorem positive_time : 0 < a := zero_lt_one.trans g.chosen.1

theorem fine (hn : m ≤ n) : 100*step a n ≤ u/512 := by
  linarith only [Terminal.Bridge.decreasing g.positive_time hn,g.upper,g.basis.positive]

theorem budget (hn : m ≤ n) : 20*step a n ≤ u/1024 := by
  linarith only [g.fine hn,g.basis.positive]

theorem aligned (b : Bool) :
    Select.Aligned κ a (ball 0 (if b then q else p)) := by
  have hh : ((0:ℂ),if b then q else p) ∈ W := by
    cases b <;> simp [support,Circle.list,Circle.annulus]
  refine ⟨W,⟨(g.original g.first false).1,union_subset (whole_edge _) (edge hh)⟩,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  exact g.spaced 0 g.first _ (Nat.le_succ_of_le hn)

end Prepared

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
