module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Series

/-! Average the four-row cutoff under a fixed positive reference.
Both replacement errors and the remaining determinant need
only a first moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset
open WordJet (Direction)
open Density (Moments)
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Classical

namespace Four

variable {I : Type*} {N : I → ℕ} {X : I → Type} [∀ i, Fintype (X i)]
    {w : ∀ i, X i → ℝ} {x : ∀ i, X i → Four} {P : RingSeminorm Direction}

theorem average (hw : ∀ i o, 0 ≤ w i o) (hc : Moments N w (fun i o => cost P (x i o))) :
    ∃ C ≥ (0:ℝ), ∃ d : ℕ, ∀ (i : I) (y : X i → Four), ∀ t ≥ (1:ℝ),
      ∑ o, w i o * P (x i o).residual ≤
      t^2 * ((∑ o, w i o * changeSize P (x i o) (y o)) + ∑ o, w i o * P (y o).det) +
        t⁻¹ * (C * stageWeight d (N i)) := by
  obtain ⟨C,hC,d,h⟩ := hc 2
  refine ⟨C,hC,d,fun i y t ht => ?_⟩
  refine le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h i) (inv_nonneg.mpr (zero_le_one.trans ht))))
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun o _ => ?_
  rw [sq_abs,← mul_add,mul_left_comm (t^2),mul_left_comm t⁻¹,← mul_add]
  exact mul_le_mul_of_nonneg_left (cutoff P _ _ ht) (hw i o)

end Four

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
