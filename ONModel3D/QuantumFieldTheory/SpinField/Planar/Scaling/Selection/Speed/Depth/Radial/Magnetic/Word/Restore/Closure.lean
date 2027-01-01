module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Calibrated

/-! The panel and the reference pairs stay fixed while the representative approaches its true magnetic word. Preserve positivity and all subword estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore

open Critical Reference MeasureTheory Filter Finset
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index referenceMass shell thickness)
open Network.Flow (Frame)
open Network.Flow.Mark (Book)
open Contact (marks stationaryPoint)
open Meet.Weight (start)
open Meet.Marker (word rest Second)
open Meet.Calibration (normalized)
open scoped Classical Topology


theorem closure {A : Type} {T : Profile.Panel A} {u : T.Test → ℝ} {z : ℕ → ℝ} {x : ℝ}
    {j : ℕ} {B L c : ℝ} (hz : Tendsto z atTop (𝓝 x))
    (h : ∀ᶠ n in atTop, T.Positive u ∧ T.Restores u (z n) j B L c) :
    T.Positive u ∧ T.Restores u x j B L c := by
  obtain ⟨n,hp,hr⟩ := h.exists
  exact ⟨hp,hr.subword,le_of_tendsto ((tendsto_const_nhds.sub hz).abs)
    (h.mono fun _ hi => hi.2.total)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore
end
