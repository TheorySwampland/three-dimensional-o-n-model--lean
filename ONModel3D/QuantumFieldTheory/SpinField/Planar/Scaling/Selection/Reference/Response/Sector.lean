module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response.Local
import Mathlib.Tactic.Positivity

/-! Comparing derivatives on the odd sector at two even backgrounds.
Only the output embedding has to be isometric. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response

open Tuning

variable {V W E F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A common bound on the second derivative in the full space also
controls the difference of the restricted operators on the odd sector. -/
theorem sector {T : E → F} {D : E → E →L[ℝ] F} {r K : ℝ} {B : E}
    (h : Regular T D r K) (hb : ‖B‖ ≤ r)
    (I : V →L[ℝ] E) (J : W →L[ℝ] F) (hi : ∀ v, ‖I v‖ ≤ ‖v‖) (hj : ∀ w, ‖J w‖ = ‖w‖)
    (A L : V →L[ℝ] W) (ha : ∀ v, J (A v) = D 0 (I v)) (hl : ∀ v, J (L v) = D B (I v)) :
    ‖L - A‖ ≤ K*‖B‖ := by
  have he := derivative h hb (J := D 0) (a := 0) (by simp) le_rfl
  rw [add_zero] at he
  have hk := h.nonneg
  refine (L - A).opNorm_le_bound (by positivity) fun v => ?_
  rw [← hj, sub_apply, map_sub, hl, ha, ← sub_apply]
  exact ((D B - D 0).le_opNorm _).trans (mul_le_mul he (hi v) (norm_nonneg _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Response
