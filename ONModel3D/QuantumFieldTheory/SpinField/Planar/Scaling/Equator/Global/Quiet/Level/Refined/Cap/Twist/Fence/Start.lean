module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Fence.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.First.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Every first terminal mesh fits the hypotheses of the
coarse packet estimate. The number of occupied strips has a fixed
bound even when the underlying mesh is arbitrarily fine. -/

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

def slots : ℕ := 100000000000000000

namespace Prepared

variable (g : Prepared k N p q u t κ a m)
include g

theorem room (p₀ : Mesh.Input M Ω) :
    M (closure O) ≤ M A := by
  refine p₀.net.planar.isotone (closure_ball_subset_closedBall.trans
    (closedBall_subset_ball (lt_add_of_pos_right _ ?_)))
  exact div_pos g.basis.positive (by norm_num)

theorem occupied : r₀ + 4*s₀ ≤ (slots:ℝ)*s₀ := by
  have hl := g.small_disk
  have hp := Dyadic.pos g.positive_time m
  norm_num only [slots,Nat.cast_ofNat]
  linarith only [hl,hp,g.lower]

theorem state (p₀ : Mesh.Input M Ω) (f : Reservoir.Charts M Ω U K₀ d)
    (hA : 0 ≤ A₀) (h : First.Uniform M Ω ε A₀) (he : u < ε) (hj : j < count k N) :
    First.State M Ω U (M A) κ s₀ r₀ A₀ O C₀ K := by
  have hs := g.fine (n := m) le_rfl
  have hh := g.basic hj
  refine ⟨p₀.net,p₀.unit,f.fixed,f.motion,f.motion _,g.ratio,Dyadic.pos g.positive_time m,
    ?_,g.radius_bound.2.trans (by norm_num),g.center j,closure_ball_subset_closedBall,
    g.room p₀,?_,whole_edge _,g.spaced _ hj m le_rfl,hh.count,
    fun i hi => ⟨g.bound hi,hh.upper _ hi⟩,
    ⟨ε,by linarith only [g.basis.positive,he,hs],h⟩,hA⟩
  · linarith only [hs,g.radius_bound.1,g.thin,g.basis.positive]
  exact fun _ hz => (p₀.net.planar.isotone (ball_subset_ball hs)).trans (g.space p₀.net _ hz)

end Prepared

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Fence
end
