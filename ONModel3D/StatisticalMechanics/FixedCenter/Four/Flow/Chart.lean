module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow.Radius
import Mathlib.Tactic

/-! The strengths in a leaf graph split into a continuous initial
coefficient and a positive, differentiable radial multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow

open Mesh Four.Stream Filter
open Leaf (Side Bond)
open scoped Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

def initial (q : Base N V E) (e : Bond E) : ℝ :=
  if e.2 then G.amp q true e.1 else 1

def chart (q : Base N V E) (z : ℝ × Space E) (e : Bond E) : ℝ :=
  Real.log (G.T q z.1 z.2 true e.1) - if e.2 then 0 else Real.log z.1

theorem initial_nonneg (q : Base N V E) : 0 ≤ initial G q := by
  intro e
  change 0 ≤ if e.2 then G.amp q true e.1 else 1
  split
  · exact amp_nonneg G q e.1
  exact one_pos.le

theorem continuous_initial : Continuous (initial G) := by
  refine continuous_pi fun e => ?_
  unfold initial
  split
  · exact (continuous_apply _).comp (continuous_amp G)
  exact continuous_const

variable {G} {p : Event N V E}

namespace Inside

theorem scaled_chart (h : Inside G p) :
    scaled (initial G p.1) (chart G p.1 p.2) =
      Leaf.strength (G.amp p.1 true) p.2.1 (G.T p.1 p.2.1 p.2.2 true) := by
  funext e
  rcases e with ⟨i,_|_⟩ <;>
    simp [scaled, initial, chart, Leaf.strength, Real.exp_sub, Real.exp_log h.1,
      Real.exp_log (h.2 i)]

variable [Fintype E]

theorem regular_chart (h : Inside G p) (e : Bond E) :
    RegularAt (fun q z => chart G q z e) p := by
  unfold chart
  refine ((h.radius e.1).log (h.2 e.1).ne').sub ?_
  split
  · exact RegularAt.const _ _
  exact (regular_time p).log h.1.ne'

variable [Fintype V] [DecidableEq V] [DecidableEq E]

theorem regular_pressure (h : Inside G p) (t : E → ℝ) :
    RegularAt (fun q z => pressure G t q z.1 z.2) p := by
  have he := RegularAt.pressure_scaled (r := chart G) (Leaf.src G.u G.v) (Leaf.dst V)
    (continuous_initial G) (initial_nonneg G) (Leaf.bias t) h.regular_chart
  refine he.congr ?_
  filter_upwards [h.nearby] with z hz
  rw [hz.scaled_chart]
  rfl

theorem regular_mean (h : Inside G p) (t : E → ℝ) (e : Bond E) :
    RegularAt (fun q z => Arrow.mean (Leaf.src G.u G.v) (Leaf.dst V)
      (Leaf.strength (G.amp q true) z.1 (G.T q z.1 z.2 true)) (Leaf.bias t) e) p := by
  have he := RegularAt.mean_scaled (r := chart G) (Leaf.src G.u G.v) (Leaf.dst V)
    (continuous_initial G) (initial_nonneg G) (Leaf.bias t) e h.regular_chart
  refine he.congr ?_
  filter_upwards [h.nearby] with z hz
  rw [hz.scaled_chart]

theorem regular_w (h : Inside G p) (t : E → ℝ) (i : Side E) :
    RegularAt (fun q z => Leaf.w G.u G.v (G.amp q true) t z.1 (G.T q z.1 z.2 true) i) p :=
  ((h.regular_mean t (Leaf.k i)).sub (h.regular_mean 0 (Leaf.k i))).div
    (h.radius i) (h.2 i).ne'

theorem regular_z (h : Inside G p) (t : E → ℝ) (i : Side E) :
    RegularAt (fun q z => Leaf.z G.u G.v (G.amp q true) t z.1 (G.T q z.1 z.2 true) i) p :=
  ((h.regular_mean t (Leaf.c i)).sub (h.regular_mean 0 (Leaf.c i))).div
    (h.radius i) (h.2 i).ne'

theorem regular_forward (h : Inside G p) (t : E → ℝ) (j : Index E) :
    RegularAt (fun q z => forward G t q z.1 z.2 j) p := by
  unfold forward lift
  split
  · exact (h.direction _ _).mul (h.regular_w t _)
  exact RegularAt.const _ _

theorem regular_backward (h : Inside G p) (t : E → ℝ) (j : Index E) :
    RegularAt (fun q z => backward G t q z.1 z.2 j) p := by
  unfold backward lift
  split
  · exact (h.direction _ _).mul (h.regular_z t _)
  exact RegularAt.const _ _

end Inside

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Flow
end
