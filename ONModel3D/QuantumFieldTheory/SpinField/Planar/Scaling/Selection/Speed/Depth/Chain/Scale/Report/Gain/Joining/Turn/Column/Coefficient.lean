module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column.Class

/-! Every arm coefficient transforms with the magnetic signs. The
price hypothesis is required only along the given accumulating filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column

open Finset
open scoped Classical

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3)
open Calibration.Symmetry
open Slot (Local Mass price)

variable {κ : Type} {F : Frame κ} {u : ℝ} {η : Wide} {g : Group3}

open Filter
open Acceleration.Start.Local (Coefficients amplitude)
open scoped Topology NNReal

variable {M t : ℝ} {s : ℝ≥0} {d : Coefficients F M}
    {f : ℝ → Coefficients.Values F} {ι : Type*} {l : Filter ι} [l.NeBot] {x : ι → ℝ}

def uniform (F : Frame κ) (b : Fin F.ends.count → ℝ) :=
  ∀ (g : Group3) (v : Finset Item → ℝ),
    (∑ i, b i * (polarity g.2 (F.lowWord i) *
      v ((nodes (F.lowWord i)).image (Cube.item g)))) =
      ∑ i, b i * v (nodes (F.lowWord i))

def reader (F : Frame κ) (a : Fin F.ends.count → ℝ) : Coefficients.Values F →L[ℝ] ℝ :=
  ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin F.ends.count => ℝ) i).comp
    (ContinuousLinearMap.fst ℝ (Fin F.ends.count → ℝ) ℝ)).smulRight (a i)

theorem reader_apply (F : Frame κ) (a : Fin F.ends.count → ℝ) (z : Coefficients.Values F) :
    reader F a z = ∑ i, z.1 i * a i := by
  rw [reader,_root_.sum_apply]
  rfl

theorem uniform_at [Fintype κ] (hd : d.Taylor f s t) (ht : ‖t‖ < (s:ℝ))
    (hx : Tendsto x l (𝓝[≠] 0))
    (he : ∀ᶠ i in l, ∃ b, Experiment.Price.Fixed F b ∧ (f (x i)).1 = amplitude F b)
    (j : ℕ) : uniform F (d.arm j) := by
  intro g v
  let L := fun i => polarity g.2 (F.lowWord i) * v ((nodes (F.lowWord i)).image (Cube.item g))
  let R := fun i => v (nodes (F.lowWord i))
  have hp : ∀ᶠ i in l, reader F L (f (x i)) = reader F R (f (x i)) := by
    filter_upwards [he] with i hi
    obtain ⟨b,hb,hf⟩ := hi
    rw [reader_apply,reader_apply,hf]
    exact read_fixed hb g v
  have h := identity hd ht hx (reader F L) (reader F R) hp j
  rw [reader_apply,reader_apply] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column
end
