module

public import ONModel3D.StatisticalMechanics.Cylinder.Frame.Section

/-! The first column of a Haar frame has exactly the prescribed normalized surface law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame

open MeasureTheory Vacuum Direction PhaseDiagram
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+}

theorem column_right (x : Spin N) (g : GroupO N) :
    act g x = column (g * pick x) := by rw [column_mul, pick_spec]

theorem uniform (N : ℕ+) :
    MeasurePreserving column (haar (GroupO N)) (sphereLaw N) := by
  refine ⟨continuous_column.measurable, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply continuous_column.measurable hS]
  let Z := (fun p : GroupO N × Spin N => act p.1 p.2) ⁻¹' S
  have hz : MeasurableSet Z := (continuous_act N).measurable hS
  have hr (x : Spin N) : haar (GroupO N) ((fun g => (g,x)) ⁻¹' Z) =
      haar (GroupO N) (column ⁻¹' S) := by
    have he : ((fun g => (g,x)) ⁻¹' Z) =
        (fun g => g * pick x) ⁻¹' (column ⁻¹' S) := by
      ext g
      change act g x ∈ S ↔ column (g * pick x) ∈ S
      rw [column_right]
    rw [he]
    exact (measurePreserving_mul_right _ (pick x)).measure_preimage
      (continuous_column.measurable hS).nullMeasurableSet
  have hl (g : GroupO N) : sphereLaw N (Prod.mk g ⁻¹' Z) = sphereLaw N S :=
    (act_preserving g).measure_preimage hS.nullMeasurableSet
  have he := (Measure.prod_apply_symm (μ := haar (GroupO N)) (ν := sphereLaw N) hz).symm.trans
    (Measure.prod_apply hz)
  simpa only [hr, hl, lintegral_const, measure_univ, mul_one] using he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame
end
