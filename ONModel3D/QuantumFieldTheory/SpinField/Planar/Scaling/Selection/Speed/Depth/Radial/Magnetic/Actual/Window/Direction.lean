module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window.Column

/-! Subexponential bounds on the varying detector and its
composition with a tested row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window

open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {l : Filter ℕ} {n : ℕ → ℕ} {w J : ℕ → ℝ} {D D' : Detector A X}
    {u : ℕ → ℤ → Row B X} {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {a : ℕ → ℝ}

open Meet.Green (Controlled Slow slow_of_bound observe)
open Asymptotics

theorem mild (h : Growth l (fun s => layer (r s)))
    (ha : PositiveScale l a) (i : Position l a) :
    Controlled l a (direction r i.val) := by
  obtain ⟨C,hC,hi⟩ := i.size
  have hg := h.moving ha hC hi
  let L := ContinuousLinearMap.fst ℝ X (E →L[ℝ] ℝ)
  have hL : Slow l a (fun _ => L) := slow_of_bound ha (isBigO_const_const L one_ne_zero _)
  exact hg.observe hL

theorem functional_jet (r : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (E →L[ℝ] ℝ))))
    (i : ℕ → ℤ) (m : ℕ) (y : ℕ → X) (s : ℕ) :
    jet (fun s => Kernel.functional (layer (r s)) (i s)) m y s = (jet r m y s (i s)).2 := by
  rw [← layer_jet r m y s i]
  exact Green.observe_jet (fun _ => ContinuousLinearMap.snd ℝ X (E →L[ℝ] ℝ))
    (fun s => layer (r s) (i s)) m y s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Window
end
