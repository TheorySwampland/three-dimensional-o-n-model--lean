module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Start
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform full-sector initialization at the first admissible
mesh. The direct head and all the crossing terms have now been
paid with the same absolute logarithmic loss. -/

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

open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Geometry.Wedge (Motion conjugate)

variable {U : Motion H} {C d : ℝ} {K₀ : Submodule ℂ H} {x : H}
local notation "s₀" => step a m

def initial (C A₀ : ℝ) :=
  Band.cost C + 2 * Boundary.factor slots * First.rate (A₀ * (slots:ℝ)^2 * inflation)

theorem initial_nonneg (hc : 0 ≤ C) (hA : 0 ≤ A₀) : 0 ≤ initial C A₀ :=
  add_nonneg (Band.cost_nonneg hc) (mul_nonneg (mul_nonneg zero_le_two
    (Boundary.factor_pos _).le) (First.rate_nonneg
      (mul_nonneg (mul_nonneg hA (sq_nonneg _)) inflation_pos.le)))

theorem initial_rate (hs : 0 < s) (h₁ : 0 ≤ r) (h₂ : r ≤ (slots:ℝ)*s)
    (h₃ : Log.loss s 30 ≤ inflation * Log.loss u 30)
    (hc : 0 ≤ C) (hA : 0 ≤ A₀) :
    Band.cost C + First.coefficient slots A₀ r s ≤ initial C A₀ * Log.loss u 30 := by
  have hl : 1 ≤ Log.loss u 30 := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg h₁ hs.le)
    ((div_le_iff₀ hs).mpr h₂) 2) hA
  have hh := mul_le_mul ht h₃ (by unfold Log.loss; positivity) (by positivity)
  have he : First.rate (First.amount₀ A₀ r s) ≤
      First.rate (A₀ * (slots:ℝ)^2 * inflation) * Log.loss u 30 := by
    have hw : First.amount₀ A₀ r s + 8 ≤
        (A₀ * (slots:ℝ)^2 * inflation + 8) * Log.loss u 30 := by
      unfold First.amount₀
      linarith only [hh,hl]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 162))
        (Projection.budget_nonneg 31)) zero_le_two).trans_eq ?_
    unfold First.rate
    ring
  rw [initial,add_mul,mul_assoc (2 * Boundary.factor slots)]
  exact add_le_add (le_mul_of_one_le_right (Band.cost_nonneg hc) hl)
    (mul_le_mul_of_nonneg_left he (mul_nonneg zero_le_two (Boundary.factor_pos _).le))

theorem Prepared.initial_bound [TopologicalSpace.SeparableSpace H]
    (g : Prepared k N p q u t κ a m) (p₀ : Mesh.Input M Ω)
    (f : Reservoir.Charts M Ω U K₀ d) (hA : 0 ≤ A₀)
    (h : First.Uniform M Ω ε A₀) (he : u < ε)
    (hj : j < count k N) (b : Bool) (hc : 0 ≤ C)
    (hr : Band.Budget (M O) Ω (M O).commutant (M (piece k p q N j true b t)) C)
    {i : Cyclic (M A) Ω} {v : Cyclic (M A).commutant Ω}
    (hx : Series.Sample i v M κ s₀ (piece k p q N j true b t) O
      (M ∅) (M (piece k p q N j true b t)) (M O) x) :
    ‖x‖ ≤ initial C A₀ * Log.loss u 30 := by
  obtain ⟨ι,_,_,D,hD,hx⟩ := hx
  have hS := g.state p₀ f hA h he hj
  have hg := g.gap_disk (j := j) (b := b)
  have hi := (p₀.net.planar.isotone subset_closure).trans (g.room (j := j) p₀)
  have hh := Anchor.bound p₀ hr hg ((g.path j b).nonempty _ g.index) hc hi hD
    f.fixed (f.motion _) f.motion hx (First.nonneg hS slots)
    (hS.estimate hD (leaf_edge b) (outer_edge j) hg.subset g.occupied i v)
  have hs := Dyadic.pos g.positive_time m
  have hu := g.basis.positive
  have ht := inflation_bound hs hu (by linarith only [g.upper,g.basis.narrow])
    (by linarith only [hs,g.lower])
  exact hh.trans (initial_rate hs g.base_pos.le
    (by linarith only [g.occupied,hs]) ht hc hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
