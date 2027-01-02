module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A net on only the portion of the boundary lying in the last
angular window has price proportional to the absolute height. -/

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

namespace Layout

variable (g : Layout k N p q u t κ)
include g

theorem basic (hj : j < count k N) : Family K (u/8) 20 9 := by
  have hp := g.basis.positive
  have hl := Dyadic.fourth_le (by positivity : 0 < u/8) (by linarith only [g.basis.narrow])
  exact g.family hj (by linarith only [hl,hp])

theorem original (hj : j < count k N) (b : Bool) :
    Original (envelope κ) (piece k p q N j true b t) K := by
  have hp := g.basis.positive
  exact ⟨fun i hi => lt_of_lt_of_le (by positivity) ((g.basic hj).lower i hi),
    union_subset (whole_edge _) (leaf_edge b)⟩

theorem short (hj : j < count k N) (b : Bool) (hs : 0 < s) (ht : s ≤ u) :
    Terminal.ShortAt (frontier (piece k p q N j true b t)) s (1000000*u) := by
  have hm := mul_le_mul_of_nonneg_right (Exact.multiplier_range g.index).1 g.basis.width.le
  have h₁ : s ≤ R₀*w := by linarith only [ht,hm,g.thin,g.basis.positive]
  have h₂ : R₀*w ≤ 129*32*u := by
    linarith only [mul_le_mul_of_nonneg_right (Exact.multiplier_range g.index).2
      g.basis.width.le,g.large]
  have hp := Terminal.short_inter e₀ hs h₁
    (show Edge K (Fan.region p q (angle k N j + if b then w else 0)) from
      (prefix_edge b).mono ((Finset.subset_insert ..).trans (Finset.subset_insert ..)))
  refine hp.mono Subset.rfl ?_
  have hk : ((K).card:ℝ) ≤ 9 := by exact_mod_cast (g.basic hj).count
  linarith only [h₂,mul_le_mul_of_nonneg_right hk (hs.le.trans h₁),g.basis.positive]

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
