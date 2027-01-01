module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Pencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An auxiliary outer cut is chosen close to the target. Both the cut and the annular exterior retain exactness after reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter
open Corner (circle)
open Refined.Congruence (Transport ExactWindow)
open Refined.Cell (ExteriorExact envelope chartRadius)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open scoped Topology Pointwise

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U : Motion H} {a : H} {p w : ℂ} {s b u r o δ i : ℝ}
    {A E : Set ℂ}

local notation "W" => placed (planeNet G.net) s
local notation "φ" => circle p r

namespace Distant

variable (h : Distant p w r b) (q : Pair (placed (planeNet G.net) s) u w b δ i o)
    (hd : δ ≤ 1/64)
include q hd

theorem room_left : closure (ball w o) ⊆ ball 0 4 := by
  intro z hz
  have he := mem_closedBall.mp (closure_ball_subset_closedBall hz)
  exact mem_ball.mpr (by linarith only [he,hd,q.target.room,q.right.2,dist_triangle z w 0])

theorem slice : o < b+1 := by linarith only [hd,q.right.2]

include h

theorem room_right : φ '' ball w o ⊆ envelope u := by
  rintro _ ⟨z,hz,rfl⟩
  have hv := (mem_ball.mp hz).trans (slice q hd)
  have hi : dist z w ≤ 6 := by linarith only [hv,h.small]
  have hh := (h.distortion hi (y := w) (by simp)).1
  apply mem_ball.mpr
  linarith only [hv,hh,h.small,q.target.room,h.displacement,
    Cell.chart_large q.target.ratio,dist_triangle (φ z) (φ w) 0,dist_triangle (φ w) w 0]

theorem opening : Cap.Window u (φ '' ball w o) := by
  have ho := q.target.positive.trans q.cuts.upper
  have ht : o < dist w p := by linarith only [h.small,h.near.1,h.large,slice q hd]
  have hp := power_pos ho ht
  have hr : 0 < size p r w o := mul_pos (div_pos (sq_pos_of_pos h.pos) hp) ho
  refine ⟨h.charted.opened _ (subset_closure.trans (room_left q hd)) isOpen_ball,
    h.room_right q hd,?_⟩
  rw [image_ball h.pos ho ht]
  exact Transverse.Circles.ball _ hr

theorem window (hm : Surface.State G a s) (hv : Action G s u p r U) :
    ExactWindow W u (φ '' ball w o) (ball w b) := by
  have hi := subset_closure.trans (room_left q hd)
  have he := stable h.pos h.positive h.meet
  have hj := (ball_subset_ball (x := w) q.cuts.upper.le).trans hi
  have hh := h.closed (A := ball w o) hj
  rw [he] at hh
  refine ⟨q.target.inner,h.relocate hm q.target.ratio hv hi isOpen_ball
    (h.room_right q hd) q.cuts.hull,?_⟩
  rw [← hh]
  apply h.relocate hm q.target.ratio hv (sdiff_subset.trans hi)
    (isOpen_ball.sdiff isClosed_closure) _ q.cuts.outer_ring
  exact (image_mono sdiff_subset).trans (h.room_right q hd)

variable [TopologicalSpace.SeparableSpace H]

theorem right (m : ReadingAt G a s u) (hr : Read.Dyadic.Regional G)
    (hv : Action G s u p r U) :
    Domain W a G.vacuum u (φ '' ball w o) (φ '' ball w b) := by
  have ht := (ball_subset_ball (x := w) q.cuts.upper.le).trans
    (subset_closure.trans (room_left q hd))
  have hh := h.charted.closed _ ht
  have hl := stable h.pos h.positive h.meet
  rw [hl] at hh ⊢
  apply m.domain hr (h.opening q hd) q.target _ (h.window q hd m.scene.state hv)
  rw [hh]
  exact image_mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball q.cuts.upper))

omit [TopologicalSpace.SeparableSpace H] in
theorem unitary (hv : Action G s u p r U) :
    Transport W G.vacuum G.vacuum φ (ball w o) U :=
  ⟨h.charted,room_left q hd,hv.1,hv.1,fun _ hi ho => hv.2 _ (hi.trans q.room) ho⟩

end Distant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
