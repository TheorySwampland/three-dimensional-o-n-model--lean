module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Inner.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Parity

/-! The thermal signed filter and the moving strip test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter
open scoped Topology

theorem Defect.estimate : Defect.FiniteEstimate :=
  Defect.estimate_of_inner Strip.Inner.estimate

theorem filters : FilterEstimate := Defect.estimate.filter

/-- At every vanishing mass scale, both signed tests hold along the prescribed filters. -/
theorem strip
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} (b : ℕ → Length.Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)
    (hm : Tendsto (fun i => Real.exp (t i) * Thermal.m (b i)) U (𝓝 0)) :
    StripTest b hW ht :=
  filters.exterior.strip b hW ht hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
