module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Power
import Mathlib.Tactic.Positivity

/-! Bounded Laurent coefficients at a prescribed radius. A monomial shifts the integer index and applies its coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open BoundedContinuousFunction
open scoped Ring

abbrev Line (E : Type) [NormedAddCommGroup E] := ℤ →ᵇ E

namespace Line

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The action of an operator times a monomial on Laurent coefficients. -/
def move (j : ℤ) : (E →L[ℝ] F) →L[ℝ] Line E →L[ℝ] Line F := by
  let U := fun T : E →L[ℝ] F => (T.compLeftContinuousBounded ℤ).comp
    (compContinuousCLM E ℝ ⟨fun n : ℤ => n-j,continuous_of_discreteTopology⟩)
  refine LinearMap.mkContinuous ⟨⟨U,fun T S => ?_⟩,fun c T => ?_⟩ 1 (fun T => ?_)
  · exact ContinuousLinearMap.ext fun _ => BoundedContinuousFunction.ext fun _ => rfl
  · exact ContinuousLinearMap.ext fun _ => BoundedContinuousFunction.ext fun _ => rfl
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n =>
    T.le_opNorm_of_le (x.norm_coe_le_norm (n-j))

theorem move_apply (j : ℤ) (T : E →L[ℝ] F) (x : Line E) (n : ℤ) :
    move j T x n = T (x (n-j)) := rfl

theorem move_norm (j : ℤ) (T : E →L[ℝ] F) : ‖move j T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun n =>
    T.le_opNorm_of_le (x.norm_coe_le_norm (n-j))

theorem move_comp (i j : ℤ) (T : F →L[ℝ] G) (S : E →L[ℝ] F) :
    (move i T).comp (move j S) = move (i+j) (T.comp S) := by
  apply ContinuousLinearMap.ext
  intro x
  exact BoundedContinuousFunction.ext fun n => by
    rw [ContinuousLinearMap.comp_apply,move_apply,move_apply,move_apply,sub_add_eq_sub_sub]
    rfl

theorem move_one : move 0 (1 : E →L[ℝ] E) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  exact BoundedContinuousFunction.ext fun n => by rw [move_apply,sub_zero]; rfl

theorem move_mul (i j : ℤ) (T S : E →L[ℝ] E) :
    move i T * move j S = move (i+j) (T*S) := move_comp i j T S

theorem move_pow (T : E →L[ℝ] E) (n : ℕ) :
    (move 1 T)^n = move (n:ℤ) (T^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Nat.cast_zero,move_one]
  | succ n ih => rw [pow_succ,pow_succ,ih,move_mul,Nat.cast_succ]

/-- A family supported at index zero. -/
def atom : E →L[ℝ] Line E :=
  let u := fun x : E => ofNormedAddCommGroupDiscrete
    (fun n : ℤ => if n = 0 then x else 0) ‖x‖ (fun n => by split <;> simp)
  LinearMap.mkContinuous ⟨⟨u,fun x y => BoundedContinuousFunction.ext fun n => by
    change (if n = 0 then x+y else 0) = (if n = 0 then x else 0) + (if n = 0 then y else 0)
    split <;> simp⟩,fun a x => BoundedContinuousFunction.ext fun n => by
      change (if n = 0 then a • x else 0) = a • (if n = 0 then x else 0)
      split <;> simp⟩ 1 (fun x => by
        rw [one_mul]
        refine (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun n => ?_
        change ‖if n = 0 then x else (0:E)‖ ≤ ‖x‖
        split <;> simp)

theorem atom_apply (x : E) (n : ℤ) : atom x n = if n = 0 then x else 0 := rfl

theorem atom_norm : ‖(atom : E →L[ℝ] Line E)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg x)).mpr fun n => by
    rw [atom_apply]; split <;> simp

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
