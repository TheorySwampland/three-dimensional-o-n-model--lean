module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Interior.Size

/-! The reserve in the first-zero test permits a neighborhood of
unit dilations while keeping the original anchor and increment size. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Filter QFTInfra.Foundation
open scoped Topology

theorem interior {D : Set (Point 2)} {A : Source} {ε : ℝ} (ho : IsOpen D)
    (ha : SupportedIn D A) {W : RealTest} (hw : SupportedIn D (fun _ => W))
    {U : Set (Point 2)} (hu : IsOpen U) (huA : ∀ i, tsupport ⇑(A i) ⊆ U)
    (huW : ∀ x ∈ U, W x = 1) {c : ℝ} (hc : 0 < c) (he : size (fun _ => c • W) < ε) :
    ∀ᶠ r : Spacing in 𝓝 (⟨1, zero_lt_one⟩ : Spacing),
      rescale r (A + fun _ => c • W) ∈ patch D A ε := by
  have hb : SupportedIn D (fun _ => c • W) := hw.smul hc.le
  filter_upwards [increment_near ho ha hw hu huA huW hc, size_increment_lt ha hb he]
    with r hr hs
  exact ⟨_, hr, hs hr, (add_sub_cancel _ _).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
