module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Echo.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The common physical disk has identical readings before and after each distant orthogonal inversion. -/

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

variable {x : H} {t : ℝ} [TopologicalSpace.SeparableSpace H]

theorem left (g : Pair W u w b δ i o) (m : ReadingAt G x s u) (hr : Read.Dyadic.Regional G) :
    Domain W x G.vacuum u (ball w o) (ball w b) :=
  m.domain hr ⟨isOpen_ball,g.room,Transverse.Circles.ball _ (g.target.positive.trans g.cuts.upper)⟩
    g.target (closure_ball_subset_closedBall.trans (closedBall_subset_ball g.cuts.upper))
    ⟨g.target.inner,g.cuts.hull,g.cuts.outer_ring⟩

theorem far_reading (h : Distant p w r b) (hv : Action G s u p r U)
    (hx : ReadingAt G x s u) (hy : ReadingAt G (U x) s u)
    (hr : Read.Dyadic.Regional G) (g : Pair W u w b δ i o)
    (ht : t ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u t (ball w b))
    (hg : ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ i o, Pair W u w b a i o) :
    Window.innerForm W G.vacuum u (Dyadic.step t) w b i o (U x) =
      Window.innerForm W G.vacuum u (Dyadic.step t) w b i o x := by
  obtain ⟨d,⟨j,k,q⟩,_,hd⟩ :=
    (hg.and (Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/64))).exists
  have hu := g.target.ratio
  exact invariant hx.scene hy.scene (h.unitary q hd.le hv) (left q hx hr)
    (h.right q hd.le hy hr hv) (h.ruler hu) (ruler hu h.room) (stable h.pos h.positive h.meet)
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball q.cuts.upper)) g ht ha

omit [TopologicalSpace.SeparableSpace H] in
theorem distant (q : Pair W u w b δ i o) (hr : 10^5 ≤ r) (he : r^2+b^2 = ‖p-w‖^2) :
    Distant p w r b := by
  have hw := q.target.inside (mem_ball_self q.target.positive)
  have ht : ‖w‖ < 1 + Physical.thickness u := mem_ball_zero_iff.mp hw
  refine ⟨hr,by linarith only [ht,(Strong.thickness_bounds q.target.ratio).2],
    q.target.positive,by linarith only [q.target.room,dist_nonneg (x := w) (y := 0)],?_⟩
  rwa [dist_comm,dist_eq_norm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
