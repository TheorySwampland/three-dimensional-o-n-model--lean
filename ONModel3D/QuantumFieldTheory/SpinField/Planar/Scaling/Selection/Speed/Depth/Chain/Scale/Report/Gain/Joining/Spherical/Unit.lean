module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Separated

/-! One axis value suffices at a real point of the stationary arc.
The same physical kernel and the same law enter the internal
symmetry argument and the similarity argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal OrthogonalLaw UnitTwoPoint)
open Stress.Shear.Net Filter
open scoped Topology

variable {Q μ : FieldLaw 2} {K : Kernel 2} {δ : ℝ} {n : ℕ} {x : Config 2 n}

variable {p : Seminorm ℝ (SpinTest 2)} {C : ℝ} {G : Reference.Source}

theorem Physical.twoPoint (h : Physical Q p C G μ K δ) (ho : OrthogonalLaw μ)
    (ha : K 2 ![0,0] ![0,Pi.single 0 1] = 1) : UnitTwoPoint K δ := by
  intro i j x y hxy
  have hx : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  rw [pair_components h.moments h.smooth ho i j hx,
    Thermal.Crossing.pair_of_axis h.primary ha hxy]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
end
