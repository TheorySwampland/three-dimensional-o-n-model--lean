module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Definition

/-! Uniform offset of a root inside the lattice cell. The half-open
convention selects exactly one cell even on its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory
open QFTInfra.Foundation

def cell : Set (Point 2) :=
  Set.pi Set.univ fun _ => Set.Ico (-(1 : ℝ) / 2) (1 / 2)

theorem mem_cell {x : Point 2} : x ∈ cell ↔ ∀ i, -(1 : ℝ) / 2 ≤ x i ∧ x i < 1 / 2 := by
  simp [cell, Set.mem_pi]

theorem measurableSet_cell : MeasurableSet cell :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem volume_cell : volume cell = 1 := by
  rw [cell, volume_pi, Measure.pi_pi]
  norm_num [Real.volume_Ico]

def offsetLaw : ProbabilityMeasure (Point 2) :=
  ⟨volume.restrict cell, ⟨by rw [Measure.restrict_apply_univ,volume_cell]⟩⟩

def offset (x : Point 2) : Point 2 := cell.indicator id x

theorem measurable_offset : Measurable offset :=
  measurable_id.indicator measurableSet_cell

theorem offset_mem (x : Point 2) : offset x ∈ cell := by
  by_cases hx : x ∈ cell
  · simpa only [offset,Set.indicator_of_mem hx, id_eq] using hx
  · rw [offset,Set.indicator_of_notMem hx,mem_cell]
    intro i
    norm_num

theorem norm_offset_le (x : Point 2) : ‖offset x‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [(mem_cell.mp (offset_mem x) i).1,(mem_cell.mp (offset_mem x) i).2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
