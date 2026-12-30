module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Spread
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Commute
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Projection.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation.Along
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Symmetry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Definition

/-! Every bounded test in the tangential sector is close to a polynomial of
fixed complexity in the same sector, for all rows with a large correlation
length. The projection to the sector does not increase the error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation

open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Critical MeasureTheory Filter
open Detect.Displacement.Report (wall Spread)

theorem spread {K : ℕ} (hK : 17 ≤ K) : Spread K (.axial 0) Fold.polynomial := by
  intro δ hδ
  obtain ⟨n,θ,hθ,h⟩ := near hK hδ
  refine ⟨n+n,θ,hθ,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with r h hr β ν hν hw X hX hb
  have hKr : 17*r ≤ K*r := Nat.mul_le_mul_right r hK
  obtain ⟨Y,hY,hy⟩ := h β ν hν hw X ⟨hX.bounded.1,hb⟩ hX.support
  refine ⟨Fold.project Y,Stress.Fixed.Construction.Displacement.Report.Projection.project_mem hY,
    Stress.Fixed.Construction.Displacement.Report.Projection.project_test hY,?_⟩
  have hYb := Stress.Fixed.Construction.Displacement.Report.Expansion.bounded hY
  have he : IsBoundedObservable (X - Y) := hX.bounded.sub hYb
  have hs : DependsOn (X - Y) (box (K*r) : Set Site) := fun σ τ hst => by
    rw [Pi.sub_apply,Pi.sub_apply,dependsOn_box_mono (by omega : r ≤ K*r) hX.support hst,
      dependsOn_box_mono (by omega : 3*(4*r) ≤ K*r)
        (Stress.Fixed.Construction.Displacement.Report.Expansion.properties hY).2 hst]
  have hp : X - Fold.project Y = Fold.project (X - Y) := by
    rw [Detect.Displacement.Report.project_sub,Fold.project_fixed hX]
  rw [hp,Detect.Displacement.Report.wall_project he]
  exact (Detect.Displacement.Report.Projection.project_moment
    ((bounded_update he) _)
    (Detect.Displacement.Report.support he.1 (by omega) hs)).trans hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Approximation
end
