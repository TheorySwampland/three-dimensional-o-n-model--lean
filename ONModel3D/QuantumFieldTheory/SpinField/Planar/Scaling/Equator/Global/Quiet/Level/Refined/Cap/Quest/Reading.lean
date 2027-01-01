module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Quest.Inside
import Mathlib.Tactic.Ring

/-! A common finite reading splits at every pair, without any global entropy condition on the tested state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores live mem_live live_algebra)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo Apart anti)
open Cap.Window (Fixture Measurement ring read middle front innerForm)
open Cap.Reservoir (Charts)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T V : Set ℂ} {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z Ω : H} {B : VonNeumannAlgebra H} {U : Motion H}
    {f l : Finset (Finset ι) → ℝ}
    {K : Submodule ℂ H} {q κ a b s t C δ i o δ' i' o' : ℝ} {c : ℂ}

variable [TopologicalSpace.SeparableSpace H]

omit [TopologicalSpace.SeparableSpace H] in
theorem trimmed (w : Fixture M y Ω κ c b δ i o a D l)
    (t : Parity.Tested (algebra M (envelope κ) D) x Ω (wide κ a D) f) :
    Measurement M x Ω κ a (ball c b) (ring c i o) D
      (Refinement.restrict (index (envelope κ) D (ring c i o)) f) :=
  ⟨⟨w.mesh.chart,w.mesh.ratio,w.mesh.step,w.mesh.small,w.mesh.fine,w.mesh.radial,
    w.disk,w.belt,w.margin,(Restricted.of_tested t _).trim,
    Refinement.ignores_restrict _ _⟩,w.mesh.circles,w.mesh.small_tiles⟩

theorem reading (w : Fixture M y Ω κ c b δ i o a D l)
    (t : Parity.Tested (algebra M (envelope κ) D) x Ω (wide κ a D) f)
    (hi : Reading.Inside M (envelope κ) x Ω (ball c b)) :
    Reading.value M x Ω κ a D f (ball c b) =
      front M x Ω c b i o + Window.middle κ c b i o a D f := by
  obtain ⟨h,hl,hr⟩ := Window.fixed w.mesh.toMesh w.pair w.scale w.core w.disk w.hull
  have ht := hi.indexed w.mesh.chart w.disk
  have hs := (Local.readings h t hl hr ht).1
  rw [w.core.algebra_eq w.mesh.chart,w.disk.algebra_eq w.mesh.chart,w.hull.algebra_eq w.mesh.chart] at hs
  refine hs.trans ?_
  have hm := w.trimmed.toPanel.far
  have he := (Restricted.of_tested t _).edge_trim hm
    (Cell.index_mono (A := envelope κ) (D := D) (ball_subset_ball w.pair.cuts.lower.le (x := c)))
    (Cell.index_mono (A := envelope κ) (D := D) (ball_subset_ball w.pair.cuts.upper.le (x := c)))
  have hh : algebra M (envelope κ) D ∅ = M ∅ := by simp [algebra,Cell.pack]
  rw [Window.middle,Window.read,Window.ring,Cell.index_sdiff w.core,he,Local.side,hh,front,Window.head]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
