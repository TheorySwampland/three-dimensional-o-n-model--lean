module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Volume.Surface

/-! The surface measure of any measurable set is bounded by the volume of its projection in each centred chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

variable {z w : Space} {r s d : ℝ}

def area := surface north

theorem area_apply (hz : ‖z‖ = 1) {E : Set Space} (hE : MeasurableSet E) :
    area E = ∫⁻ x in chart z ⁻¹' E, jac x := by
  rw [area,surface_eq north_norm hz,surface_apply z hE]

theorem jac_le (x : Point 2) : jac x ≤ 1 :=
  ENNReal.ofReal_le_one.mpr (pow_le_one₀ (unit_pos x).le (unit_le x))

theorem area_le (hz : ‖z‖ = 1) {E : Set Space} (hE : MeasurableSet E) :
    area E ≤ volume (chart z ⁻¹' E) := by
  rw [area_apply hz hE]
  refine (lintegral_mono (g := fun _ => 1) jac_le).trans_eq ?_
  rw [lintegral_const,Measure.restrict_apply_univ,one_mul]

theorem area_ae : ∀ᵐ p ∂area, ‖p‖ = 1 := by
  have hh : MeasurableSet {p : Space | ¬‖p‖ = 1} :=
    (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl
  rw [ae_iff,area_apply north_norm hh]
  have h : chart north ⁻¹' {p : Space | ¬‖p‖ = 1} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x h => h (chart_norm north x)
  rw [h,setLIntegral_empty]

theorem area_singleton (z : Space) : area {z} = 0 := by
  have h : Set.Subsingleton (chart north ⁻¹' {z}) :=
    fun _ hx _ hy => chart_inj north ((mem_singleton_iff.mp hx).trans
      (mem_singleton_iff.mp hy).symm)
  exact le_antisymm ((area_le north_norm (measurableSet_singleton z)).trans_eq
    (h.countable.measure_zero _)) zero_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
