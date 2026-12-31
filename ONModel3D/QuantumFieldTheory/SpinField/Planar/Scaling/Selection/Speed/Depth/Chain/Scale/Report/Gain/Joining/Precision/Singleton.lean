module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Activity

/-! In a singleton support the letter array is just one row.
The identification preserves both the unmarked sum and the
absolute cost, with no alphabet-size factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Activity

open Finset
open UniqueCFT.Report (Law)
open scoped Classical

variable {A E I : Type*} [Fintype A] [NormedAddCommGroup E] (x : I) (d : A → E)

def single (x : I) (d : A → E) : Activity A E ({x} : Finset I) :=
  d ∘ Equiv.funUnique _ _

theorem sum_single : ∑ a, single x d a = ∑ a, d a :=
  Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun _ => rfl

theorem size_single : size (single x d) = size d :=
  Fintype.sum_equiv (Equiv.funUnique _ _) _ _ fun _ => rfl

variable [NormedSpace ℝ E]

theorem residue_single (p : Law A) (a : ↥({x} : Finset I) → A) :
    single x (residue p d) a =
      single x d a - p.mass (Equiv.funUnique _ _ a) • ∑ b, single x d b := by
  rw [sum_single]
  rfl

theorem cost_single (p : Law A) {r : ℝ} (h : ∑ a, ‖d a‖ ≤ r) :
    size (single x (residue p d)) ≤ 2*r := by
  rw [size_single]
  exact (size_residue p d).trans (mul_le_mul_of_nonneg_left h zero_le_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Activity
end
