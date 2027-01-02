module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The additional radii are separated from the angular supports
and the annular supports. All original centers remain in the closed
unit disk, uniformly in the number of windows. -/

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

theorem centers (hi : i ∈ Circle.list k N j p q (multiplier t)) : ‖i.1‖ ≤ 1 := by
  rcases i with ⟨y,r⟩
  simp only [Circle.list,Circle.windows,Circle.annulus,Circle.turns,Finset.mem_union,
    Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hi
  rcases hi with ((h|h)|(h|h)|h|h|h) <;>
    simp [h.1,Circle.direction,Fan.unit]

namespace Layout

variable (g : Layout k N p q u t κ)
include g

theorem family (hj : j < count k N) (hs : s^4 ≤ u/4) : Family K s 20 9 := by
  have hR := Exact.multiplier_range g.index
  obtain ⟨h,hb⟩ := Circle.family g.basis.toStrip g.gap hR g.positive hj g.small hs g.thin
  have h₁ : s^4 ≤ 1/16 := by linarith only [g.basis.narrow,hs]
  have h₂ : s^4 ≤ r₀ := by linarith only [hs,g.thin,g.radius_bound.1,g.basis.positive]
  have h₃ : Family (insert (C₀,r₀) (Circle.list k N j p q R₀)) s 20 8 := by
    refine Packet.extend h h₂ (by linarith only [g.radius_bound.2]) ?_
    rintro ⟨y,r⟩ hi _
    rcases Finset.mem_union.mp hi with hi|hi
    · rw [dist_comm]
      apply Circle.low
      have ht : r ≤ 258*w := by
        simp only [Circle.windows,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hi
        rcases hi with h|h <;> linarith only [h.2,g.basis.width,
          mul_le_mul_of_nonneg_right hR.2 g.basis.width.le]
      exact (by linarith only [ht,g.radius_bound.1,hs,g.thin,g.basis.positive] : r+s^4 ≤ r₀)
    apply Circle.low
    change r₀ + s^4 ≤ r
    rcases Finset.mem_union.mp hi with hi|hi
    · linarith only [g.radius_bound.2,h₁,(Circle.annulus_radius g.basis.toStrip hi).1]
    linarith only [g.radius_bound.2,h₁,Circle.turns_radius hi,Real.one_lt_sqrt_two]
  have h₄ : 4+1/10 < chartRadius κ ∧ chartRadius κ ≤ 5 := by
    unfold chartRadius
    constructor <;> linarith only [g.ratio.1,g.ratio.2]
  refine Packet.extend h₃ (by dsimp; linarith only [h₁,h₄.1])
    (by dsimp; linarith only [h₄.2]) ?_
  intro i hi _
  have hi' : i.2 ≤ 4 := by
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact g.radius_bound.2.trans (by norm_num)
    exact hb _ h
  rw [dist_comm]
  apply Circle.low
  exact (by linarith only [hi',h₁,h₄.1] : i.2+s^4 ≤ chartRadius κ)

theorem bound (hi : i ∈ K) : ‖i.1‖ ≤ 1 := by
  rcases Finset.mem_insert.mp hi with rfl|hi
  · simp
  rcases Finset.mem_insert.mp hi with rfl|hi
  · exact g.center _
  exact centers hi

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
