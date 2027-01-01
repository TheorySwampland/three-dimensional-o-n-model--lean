module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Comparison

/-! Use either the next physical visit or the stationary target at the same moving cutoff and against the same source jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Track (Long)
open Magnetic.Word.Random (Kernel)
open Meet (PositiveScale window depth)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {K : Channel (width m) A} {U : ℤ → Reference.Expansion ℕ A X}
    {p z : ℕ → ℤ → Letters A} {l L : Filter ℕ} {T N j : ℕ → ℕ}
open Chain.Scale.Report (gap)
variable {a : ℕ → ℝ} {D : ℕ} {Z : Detector A X} {y : ℕ → X}

theorem Source.trial [Nonempty A] (h : Source l T K z U) (hp : Target l T K p)
    (hn : Narrow l N T) (hm : 1 ≤ m) (hc : Meet.Mixing.Interior K)
    (ha : PositiveScale l a) (hd : ∀ D : ℕ, ∀ᶠ s in l, depth a D s ≤ N s)
    (hy : ∀ᶠ s in l, ‖gap Z p z s 0‖ ≤ a s)
    (hv : Actual.Drift.Variation l a Z p z U) :
    Trial l a K p U (fun s => gap Z p z s 0) := by
  refine Trace.trial hm hc (fun _ hD => Observation.top ha hD) ?_
  intro D hD
  have hj := Observation.top ha hD
  have ht := hn.long le_rfl hj (hd D)
  exact Observation.comparison ha hD hy hp.positive h.positive h.reads h.consistent
    ht (h.forward l le_rfl _ hj ht) (hp.updates _ hj ht) (h.controlled l le_rfl _ hj ht)
    (hp.screened _ hj ht) (h.screened _ hj ht) (h.cost le_rfl hj ht) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
