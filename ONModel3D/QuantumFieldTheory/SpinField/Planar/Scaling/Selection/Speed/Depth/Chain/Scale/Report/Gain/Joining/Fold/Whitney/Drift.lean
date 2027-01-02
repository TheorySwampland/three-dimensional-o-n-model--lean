module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Shift

/-! The drift inherits the same all-order change of base as its two detector rows, including their actual zeroth coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000

open Critical Filter Asymptotics Finset Meet Reference Network
open Selection.Path Selection.Path.Series
open WordJet PowerSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {U : ℤ → Reference.Expansion ℕ A X}
    {κ : Type} {F : Flow.Frame κ}
    {p : ℕ → ℕ → F.Tone → X → Direction}

theorem next_time (hw : PositiveScale l w) (hr : Depth.Reserve l w) :
    Tendsto (fun s => s+1) l l := by
  simpa only [show Depth.move 1 = fun s : ℕ => s+1 from funext Depth.move_one] using hr.move hw 1

theorem Cylinders.drift (h : Cylinders l w d U) (D : Detector A X)
    (hw : PositiveScale l w) (hr : Depth.Reserve l w)
    (hd : Tendsto d l (𝓝 0))
    (hb : ∀ i z, BoundedCoeff l (U i D.sites z)) :
    let V := D.series (U 1) - D.series (U 0)
    Move.Translates l w d V (fun s => V (s+1)) := by
  have hn (i : ℤ) (z : ↥D.sites → A) :
      BoundedCoeff l (fun s => U i D.sites z (s+1)) :=
    bounded_reindex (hb i z) (next_time hw hr)
  exact Move.drift D (u₀ := U 0) (u₁ := U 1)
    (v₀ := fun S z s => U 0 S z (s+1)) (v₁ := fun S z s => U 1 S z (s+1))
    (hb 0) (hb 1) (hn 0) (hn 1)
    (fun z => h.translates hw hd 0 z (hb 0 z) (hn 0 z))
    (fun z => h.translates hw hd 1 z (hb 1 z) (hn 1 z)) hw hd

open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Base ℕ E Y} {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (E × Y))}
    {T : Meet.Detection.Cylinders A Y}

theorem drift (h : Cylinders l w d (T.words b R)) (D : Detector A X)
    (hw : PositiveScale l w) (hr : Depth.Reserve l w) (hd : d =O[l] w)
    (hb : ∀ i z, BoundedCoeff l (T.words b R i D.sites z)) :
    Move.Translates l w d (b.drift (T.operator D) R) (fun s => b.drift (T.operator D) R (s+1)) := by
  rw [← T.drift]
  exact h.drift D hw hr (hd.trans_tendsto hw.zero) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
