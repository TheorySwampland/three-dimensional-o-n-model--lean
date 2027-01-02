module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Circle.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the aperture constants once. A terminal disk contributes
one original circle in addition to the common envelope and the
seven supporting circles already used in the node estimates. -/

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

/-- A fixed multiple, large enough for the transverse chord
estimate at the prescribed depth. -/
def span : ℝ := 1000000000

def hood (k N : ℕ) (q u t : ℝ) (j : ℕ) :=
  ball (origin q span (Fan.width k N) u t (point (angle k N j))) (radius span (Fan.width k N) u t)

def enlarged (k N : ℕ) (q u t : ℝ) (j : ℕ) :=
  ball (origin q span (Fan.width k N) u t (point (angle k N j))) (radius span (Fan.width k N) u t + u/256)

def support (k N : ℕ) (p q u t κ : ℝ) (j : ℕ) :=
  insert ((0:ℂ),chartRadius κ)
    (insert (origin q span (Fan.width k N) u t (point (angle k N j)),radius span (Fan.width k N) u t)
      (Circle.list k N j p q (multiplier t)))

structure Layout (k N : ℕ) (p q u t κ : ℝ) : Prop where
  basis : Dome.Basis p q u (Fan.width k N) (1/16) span
  positive : 0 < k
  small : Fan.width k N ≤ 1/10000
  thin : 16*u ≤ Fan.width k N
  gap : p + u/4 ≤ q
  index : t ∈ Ioo (1:ℝ) 2
  ratio : κ ∈ Ioo (1:ℝ) 2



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

theorem large : w ≤ 32*u := by linarith only [g.basis.minimum]

theorem radius_bound : 300*w ≤ r₀ ∧ r₀ ≤ 1/2 := by
  have hu := mul_pos g.basis.positive (zero_lt_one.trans g.index.1)
  have hi : span*w ≤ r₀ := by
    rw [radius,le_div_iff₀ (Exact.positive g.basis.valid g.index)]
    exact (mul_le_of_le_one_right (mul_pos g.basis.length g.basis.width).le
      (Exact.scale_range g.basis.valid g.index).2).trans
      (le_add_of_nonneg_right (div_pos hu (by norm_num)).le)
  refine ⟨(mul_le_mul_of_nonneg_right (by norm_num [span] : 300 ≤ span) g.basis.width.le).trans hi,?_⟩
  linarith only [g.basis.bounded g.index,g.basis.radius,g.small]

theorem base_pos : 0 < r₀ := g.basis.radius_pos g.index

theorem center (j : ℕ) :
    ‖origin q span w u t (point (angle k N j))‖ ≤ 1 := by
  have hh := g.basis.clearance g.index (Fan.unit (angle k N j))
  have hb := (Exact.room g.basis.valid g.index
    (g.basis.toStrip.core.trans_le g.basis.order) g.basis.margin).2
  linarith only [hh,hb,g.basis.positive,g.base_pos]

theorem outer (j : ℕ) : hood k N q u t j ⊆ Exact.outer q u t :=
  g.basis.charted g.index (Fan.unit _)

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
