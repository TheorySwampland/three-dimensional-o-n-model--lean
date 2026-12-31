module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Fixed.Anchor
import Mathlib.Tactic.NormNum

/-! Realization-by-realization form of the contact estimate.
The ambient Hilbert space may change with the mesh filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact

open Critical Filter NonGaussian
open scoped Topology

variable {S : LatticeFamily} {X : FieldLaw 2}

def HasGrids (S : LatticeFamily) (X : FieldLaw 2) : Prop :=
  ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing), Reheat.Realization S b a z X →
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop → (∀ n, (a n).val = (Real.exp (t n))⁻¹) →
      Grids b t

theorem available_of_grids (htw : Current.BoundedTwist) (g : HasGrids S X) :
    Available S X := by
  intro b a z h t ht he
  have hz : Tendsto (fun i => Real.exp (t i) * Thermal.m (b i)) atTop (𝓝 0) := by
    simpa only [he,inv_inv] using h.mass
  have ha : (1:ℝ)/128 ∈ Set.Ioo (0:ℝ) (1/64) := by constructor <;> norm_num
  have hD := drift_input htw
  exact ((g b a z h t ht he).prices htw hz).windows hD ht ha (Surface.Fixed.anchored hD ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Contact
end
