module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sum of the subsequent mesh changes has only the same
logarithmic loss as the initial price, uniformly in the height. -/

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

variable {m : ℕ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {A₀ ε : ℝ}

local notation "ρ" => Dome.ratio span (1/16)

def inflation : ℝ := (1 + |Real.log 1000000|)^30

theorem inflation_pos : 0 < inflation := by unfold inflation; positivity

theorem inflation_bound (hs : 0 < s) (hu : 0 < u) (ht : s ≤ 1) (hl : u ≤ 1000000*s) :
    Log.loss s 30 ≤ inflation * Log.loss u 30 := by
  have he := Real.log_le_log hu hl
  rw [Real.log_mul (by norm_num) hs.ne'] at he
  rw [Log.loss,inflation,Log.loss,← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [abs_of_nonpos (Real.log_nonpos hs.le ht)]
  linarith only [he,neg_le_abs (Real.log u),le_abs_self (Real.log 1000000),
    mul_nonneg (abs_nonneg (Real.log 1000000)) (abs_nonneg (Real.log u))]

def later (C q : ℝ) :=
  100000000000 * Boundary.multiplier 40 40 * (2 * Series.price C * inflation) * Series.total q

theorem later_nonneg (h : 0 ≤ A₀) (q : ℝ) : 0 ≤ later A₀ q := by
  have h₁ := inflation_pos
  have h₂ := Boundary.multiplier_pos 40 40
  have h₃ := Series.total_nonneg q
  have h₄ := Series.positive h
  unfold later
  positivity

theorem Prepared.cost (g : Prepared k N p q u t κ a m) (hA : 0 ≤ A₀) (d : ℝ) :
    Series.base A₀ (1000000*u) (step a m) * Series.total d ≤ later A₀ d * Log.loss u 30 := by
  have hs := Dyadic.pos g.positive_time m
  have hu := g.basis.positive
  have hp := Boundary.multiplier_pos 40 40
  have h₁ : Lever.factor (1000000*u) (step a m) ≤ 100000000000 * Boundary.multiplier 40 40 := by
    rw [Lever.factor,div_le_iff₀ hs,mul_right_comm 100000000000]
    exact mul_le_mul_of_nonneg_right (by linarith only [g.lower,hs]) hp.le
  have h₂ := inflation_bound hs hu (by linarith only [g.upper,g.basis.narrow])
    (by linarith only [g.lower,hs])
  have h₃ := Series.positive hA
  have hg : 0 ≤ Log.loss (step a m) 30 := by unfold Log.loss; positivity
  have h₄ := mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂
    (show 0 ≤ 2*Series.price A₀ by positivity)) (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_right h₄ (Series.total_nonneg d)).trans_eq ?_
  unfold later
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
