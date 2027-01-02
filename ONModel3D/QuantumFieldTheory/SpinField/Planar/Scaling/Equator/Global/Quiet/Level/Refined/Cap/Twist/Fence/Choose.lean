module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One dyadic time resolves the radii for all angular indices
from a prescribed starting level onward. The starting mesh is
comparable to the height by absolute constants. -/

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

structure Prepared (k N : ℕ) (p q u t κ a : ℝ) (m : ℕ) : Prop
    extends Layout k N p q u t κ where
  chosen : a ∈ Ioo (1:ℝ) 2
  upper : 18*step a m ≤ u/4096
  lower : u/4096 ≤ 19*step a m
  spaced : ∀ j < count k N, ∀ n ≥ m, Spaced (support k N p q u t κ j) (step a n)

theorem Layout.first (g : Layout k N p q u t κ) : 0 < count k N := by
  have hi := g.positive
  unfold count
  positivity

theorem Layout.choose (g : Layout k N p q u t κ) :
    ∃ a m, Prepared k N p q u t κ a m := by
  let W := support k N p q u t κ 0
  have hu := g.basis.positive
  have hs : 0 < u/4096 := by positivity
  have h₁ : u/4096 ≤ 1 := by linarith only [g.basis.narrow]
  have hK : ∀ i ∈ W, 0 < i.2 ∧ i.2 ≤ 20 := fun i hi =>
    ⟨(g.original g.first false).1 i hi,(g.basic g.first).upper i hi⟩
  have h₂ : (W.card:ℝ)*(20+2)*64*(u/4096)^2 < 1/100 := by
    have hm : (W.card:ℝ) ≤ 9 := by exact_mod_cast (g.basic g.first).count
    have h₃ := mul_le_mul_of_nonneg_right hm (sq_nonneg (u/4096))
    linarith only [h₃,pow_le_pow_left₀ hu.le g.basis.narrow 2]
  obtain ⟨a,m,ha,_,hl,hr,hg⟩ := Terminal.Bridge.choose hs h₁
    (by norm_num : (0:ℝ) ≤ 20) hK h₂ (P := fun _ => True) (.of_forall fun _ => trivial)
  refine ⟨a,m,g,ha,hl,hr,fun j hj n hn => ?_⟩
  have hp := zero_lt_one.trans ha.1
  have hv : step a n ≤ u/8 := by
    linarith only [Terminal.Bridge.decreasing hp hn,hl,hu]
  have ht := pow_le_pow_left₀ (Dyadic.pos hp n).le hv 4
  have h := g.basic hj
  refine ⟨fun i hi => ht.trans (h.lower i hi),fun i hi i' hi' hn =>
    ht.trans (h.gap i hi i' hi' hn),?_⟩
  intro i hi k hk
  obtain ⟨z,hz,he⟩ := same hi
  rw [← he]
  exact hg n hn z hz k hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
