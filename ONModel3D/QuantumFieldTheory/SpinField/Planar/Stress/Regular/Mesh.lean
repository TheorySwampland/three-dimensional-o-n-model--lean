module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Definition.Insertion

/-! # Mesh and relative scale at a fixed physical half-width -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

/-- A stencil with integer radius `R` has face-diagonal distance `√2 t` from its center. -/
def ratioMesh (t : Spacing) (R : ℕ+) : Spacing :=
  ⟨t.val * (R.val : ℝ)⁻¹, mul_pos t.property (inverseWidth R).property⟩

theorem ratioMesh_vanishing (t : Spacing) :
    Tendsto (fun R : ℕ+ => (ratioMesh t R).val) atTop (𝓝 0) := by
  have hr : Tendsto (fun R : ℕ+ => (R.val : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  simpa only [ratioMesh, mul_zero] using! hr.inv_tendsto_atTop.const_mul t.val

/-- Relative factor between the growing stencil and the magnetic pair
at the current mesh. Each of the two magnetic legs changes its unit. -/
def splitRatio (z : Spacing → Spacing) (D : Calibration) (Δ : ℝ) (c : Part)
    (t : Spacing) (R : ℕ+) : ℝ :=
  t.val ^ (-2 * Δ) * ((z (inverseWidth R)).val / (z (ratioMesh t R)).val) ^ 2 *
    (D.factor c R.val / D.factor c (resolution (ratioMesh t R)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
