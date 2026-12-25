module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Angle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Base
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold.Wall

/-! The finite site-mirror comparison of sector/fold.md (2), tested
against linear combinations. The radial derivative removes the legs
entering from the plane, retaining the same center charge on both copies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold

open MeasureTheory NonGaussian.Bridge

/-- All simultaneous tests of the vertex losses and the surviving
correlations hold on the same finite graph. -/
theorem comparison {I E : Type} [Fintype I] [Fintype E]
    (F : Position.Fold I) (g : Graph I E) (hs : Symmetric F g) : Comparison F g := by
  refine comparison_of_integral F g hs fun c P _ ha hl => ?_
  obtain ⟨w, p, l, hw, he⟩ := wall_decomposition F g hs
  have hr := read_nonneg (interior F g) (c := c) (P := P)
    (fun _ h0 h1 => base_nonneg _ ha hl h0 h1) zero_le_one le_rfl
  refine (wall_nonneg _ hr w hw p l).trans_eq (integral_congr_ae ?_)
  filter_upwards with z
  rw [he, cost, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Fold
