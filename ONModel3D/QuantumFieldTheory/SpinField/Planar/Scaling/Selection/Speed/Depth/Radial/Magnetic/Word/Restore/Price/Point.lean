module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Hilbert

/-! Apply Cauchy at the changed leg and pay the geometry of the entire remaining product just once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price

open MeasureTheory Filter Finset Real
open Meet.Marker (Second word rest predict Reads Record separate_cost separate_first restoration_cost)
open Meet.Calibration (pairing)
open WordJet (Table)
open scoped Classical

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Finset I} {f q : I → Ω → ℝ} {E η B K δ : ℝ}

theorem points [DecidableEq I] (hη : 0 ≤ η) (hE : 0 ≤ E)
    (hf : ∀ i ∈ S, MemLp (f i) 2 μ)
    (he : ∀ i ∈ S, Second μ (f i - q i) η)
    (hm : ∀ T ⊆ S, ∀ i ∈ S, i ∉ T → Second μ (rest S T i f q) E) :
    |(∫ x, word S f x ∂μ) - ∫ x, word S q x ∂μ| ≤ S.card * (η*E) := by
  refine Meet.Marker.compare_word fun T hT i hi hi' => ?_
  have hv := hf i hi
  have hh := hm T hT i hi hi'
  have hq : MemLp (q i) 2 μ := by simpa only [sub_sub_cancel] using hv.sub (he i hi).1
  have hsub := integral_sub (hv.integrable_mul hh.1) (hq.integrable_mul hh.1)
  simp only [Pi.mul_apply,← sub_mul] at hsub
  rw [← hsub]
  exact pairing (he i hi) hh hη hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Price
end
