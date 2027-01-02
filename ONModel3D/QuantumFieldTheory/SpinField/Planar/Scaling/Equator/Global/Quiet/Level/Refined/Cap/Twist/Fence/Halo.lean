module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Band.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform positive margins for the first terminal mesh, in
the native coordinates of the common planar chart. -/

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

theorem step_size : (1:ℝ)/16384 ≤ (1-ρ)*span := by
  norm_num [Dome.ratio,span]

theorem ratio_mem : ρ ∈ Ioo (0:ℝ) 1 :=
  Dome.ratio_range (by norm_num [span]) (by norm_num)

namespace Layout

variable (g : Layout k N p q u t κ)
include g

theorem path (j : ℕ) (b : Bool) : Exact.Path u q (fun t => piece k p q N j true b t) :=
  Exact.piece_path g.basis.toStrip g.basis.margin g.positive g.basis.narrowest j _ _

theorem fit : E ⊆ ball C₀ (r₀ * ρ) :=
  g.basis.fit g.index (Fan.unit _) inter_subset_left ((g.path j b).bound t g.index)

theorem gap_disk : Band.Gap E O :=
  ⟨(g.path j b).opened _ g.index,isOpen_ball,isBounded_ball,⟨_,mem_ball_self g.base_pos⟩,
    g.basis.strict g.index (Fan.unit _) inter_subset_left ((g.path j b).bound t g.index)⟩

theorem margin : Layer.Buffer E O (u/1024) := by
  have hm : span*w ≤ r₀ := by
    rw [Dome.radius,le_div_iff₀ (Exact.positive g.basis.valid g.index)]
    have hh := mul_le_of_le_one_right (mul_pos g.basis.length g.basis.width).le
      (Exact.scale_range g.basis.valid g.index).2
    exact hh.trans (le_add_of_nonneg_right (div_pos (mul_pos g.basis.positive
      (zero_lt_one.trans g.index.1)) (by norm_num)).le)
  have he := Layer.edge (g.fit (j := j) (b := b)) ratio_mem.2.le hm
  intro x hx y hy
  exact (show u/1024 ≤ (1-ρ)*(span*w) by
    linarith only [g.thin,mul_le_mul_of_nonneg_right step_size g.basis.width.le]).trans (he _ hx _ hy)

theorem space (m : Seamless M) (z : ℂ) (hz : z ∈ closure O) :
    M (ball z (u/512)) ≤ M A := by
  refine m.planar.isotone ?_
  intro y hy
  exact mem_ball.mpr ((dist_triangle y z _).trans_lt (by
    linarith only [mem_ball.mp hy,mem_closedBall.mp (closure_ball_subset_closedBall hz),
      g.basis.positive]))

theorem available (j : ℕ) : (hood k N q u t j).Nonempty :=
  ⟨_,mem_ball_self g.base_pos⟩

theorem small_disk : r₀ ≤ 100000000000*u := by
  have he := g.basis.bounded g.index
  unfold span at he ⊢
  linarith only [he,g.large,g.basis.positive]

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
