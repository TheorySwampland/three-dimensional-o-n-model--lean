module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Resolvent
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Renew.Inverse

/-! Separate an invertible backward part from a forward contraction. The two-sided coefficient shift then has no fixed direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open scoped Ring

variable {H U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

theorem swap (a : U →L[ℝ] H) (b : H →L[ℝ] U) (h : IsUnit (1 - b.comp a)) :
    IsUnit (1 - a.comp b) :=
  Renew.one_sub_comp_unit a b h

/-- On the low subspace, the inverse step contracts. -/
theorem backward [CompleteSpace U] {A R : U →L[ℝ] U} (h : A*R = 1) (h' : R*A = 1)
    (hr : ‖R‖ < 1) : IsUnit (1-A) := by
  have hu : IsUnit A := ⟨⟨A,R,h,h'⟩,rfl⟩
  have he : 1-A = -(A*(1-R)) := by rw [mul_sub,h,mul_one,neg_sub]
  rw [he]
  exact (hu.mul (isUnit_one_sub_of_norm_lt_one hr)).neg

/-- The complementary block does not have to be invariant. Only the
low subspace must be invariant, with the step prescribed on it. -/
theorem dichotomy [CompleteSpace H]
    (T : H →L[ℝ] H) (J : U →L[ℝ] H) (P : H →L[ℝ] U) (A : U →L[ℝ] U)
    (hp : ∀ x, P (J x) = x) (hj : ∀ x, T (J x) = J (A x))
    (hh : ‖T * (1 - J.comp P)‖ < 1) (hl : IsUnit (1-A)) : IsUnit (1-T) := by
  let L := T.comp J
  have he : P.comp L = A := by
    apply ContinuousLinearMap.ext
    intro x
    change P (T (J x)) = A x
    rw [hj,hp]
  have h₁ := swap L P (by rw [he]; exact hl)
  have h₂ : 1-T = (1 - T * (1 - J.comp P)) * (1 - L.comp P) := by
    apply ContinuousLinearMap.ext
    intro x
    change x - T x = x - T (J (P x)) - T ((x - T (J (P x))) - J (P (x - T (J (P x)))))
    rw [hj,map_sub P,hp,map_sub J,sub_sub_sub_cancel_right,map_sub T,← hj]
    abel
  rw [h₂]
  exact (isUnit_one_sub_of_norm_lt_one hh).mul h₁

open Line

/-- Lift the dichotomy to bounded Laurent coefficients. -/
theorem shifted_unit [CompleteSpace H] [CompleteSpace U]
    (t : H →L[ℝ] H) (j : U →L[ℝ] H) (p : H →L[ℝ] U) (a r : U →L[ℝ] U)
    (hp : ∀ x, p (j x) = x) (hj : ∀ x, t (j x) = j (a x))
    (hh : ‖t * (1 - j.comp p)‖ < 1)
    (h : a*r = 1) (h' : r*a = 1) (hr : ‖r‖ < 1) : IsUnit (1 - move 1 t) := by
  refine dichotomy (move 1 t) (move 0 j) (move 0 p) (move 1 a) ?_ ?_ ?_ ?_
  · intro x
    exact BoundedContinuousFunction.ext fun n => by simp only [move_apply,sub_zero,hp]
  · intro x
    exact BoundedContinuousFunction.ext fun n => by simp only [move_apply,sub_zero,hj]
  · rw [move_comp,zero_add]
    have he : (1 : Line H →L[ℝ] Line H) - move 0 (j.comp p) = move 0 (1 - j.comp p) := by
      rw [map_sub,move_one]
    rw [he,move_mul,add_zero]
    exact (move_norm _ _).trans_lt hh
  · refine backward (R := move (-1) r) ?_ ?_ ((move_norm _ _).trans_lt hr)
    · rw [move_mul,h,add_neg_cancel,move_one]
    rw [move_mul,h',neg_add_cancel,move_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
