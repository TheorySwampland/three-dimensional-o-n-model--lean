module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Finite
import Mathlib.Tactic.Linarith

/-! Refit a single finite chart to further vectors. All four
conditions determining a measurement concern the same circular
cuts and the same cell anchors. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open Set Metric
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Cell (envelope index algebra sheets wide)
open Refined.Surface (State Sample)
open Refined.Reading (Ordinary Detects)
open Belt (Display)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x y Ω : H}
    {κ s a i b o : ℝ} {c : ℂ} {ι : Type} [DecidableEq ι] [Fintype ι]
    {D : ι → Set ℂ} {f : Finset (Finset ι) → ℝ}

structure Vector (G : Ground H) (x : H) (κ s : ℝ) : Prop where
  state : State G x s
  unit : ‖x‖ = 1
  finite : Ordinary (placed (planeNet G.net) s) x G.vacuum κ

theorem probe (h : Pair M κ c b a i o) (m : Cap.Partition M x Ω κ a D f)
    (e : Cell.Resolves (envelope κ) D (ball c b)) :
    Probe (algebra M (envelope κ) D) (index (envelope κ) D (ball c b)) x Ω (wide κ a D) f :=
  ⟨m.tested,(m.ordinary.chart.mono m.chart.net m.tested.unit m.tested.base.vacuum.unit
    h.target.inside).indexed m.chart e⟩

variable [TopologicalSpace.SeparableSpace H]

local notation "P" => placed (planeNet G.net) s

theorem fit (h : Vector G x κ s) (d : Cap.Partition P y G.vacuum κ a D f) :
    ∃ g, Cap.Partition P x G.vacuum κ a D g := by
  obtain ⟨g,ht,hi⟩ := Refinement.common d.chart d.tested.base
    (Transverse.Circles.ball 0 (Cell.chart_pos d.ratio)) d.circles
    (by linarith only [d.step] : 0 < a/8) d.small_tiles h.unit
    (Detects.placed h.state.actual h.state.scale) (Detects.placed h.state.vacuum h.state.scale)
  exact ⟨g,⟨d.chart,d.ratio,d.step,d.small,d.fine,ht,h.finite⟩,d.circles,d.radial,d.small_tiles,hi⟩

omit [TopologicalSpace.SeparableSpace H] in
theorem rings (h : State G x s) (w : Display P x G.vacuum κ c b a i o) :
    Rings (algebra P (envelope κ) w.D)
      (index (envelope κ) w.D (ball c i)) (index (envelope κ) w.D (ball c b))
      (index (envelope κ) w.D (ball c o)) G.vacuum (wide κ a w.D) (sheets κ a w.D) := by
  have g := w.toPair
  obtain ⟨hi,ho⟩ := g.far w.mesh.toMesh w.core w.disk w.hull
  obtain ⟨hl,hc⟩ := ladder h g
  refine ⟨g.nested w.mesh.toMesh w.core w.disk w.hull,?_,?_,hi,ho,fun _ hx => hx.1 rfl,?_⟩
  · rw [w.core.algebra_eq w.mesh.chart,w.disk.algebra_eq w.mesh.chart,w.hull.algebra_eq w.mesh.chart]
    exact hl
  · rw [w.core.algebra_eq w.mesh.chart]
    exact hc
  exact fun _ _ => Cell.grid_far w.mesh.step (by linarith only [w.mesh.step] : 5*(a/8) ≤ a) w.mesh.fine

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
