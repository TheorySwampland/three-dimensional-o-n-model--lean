module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram.Evaluate
import Mathlib.Tactic.Ring

/-! The pointwise determinant bound for arbitrary ferromagnetic XY
characters with two fixed phase templates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram

open MeasureTheory StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

/-- Feed the two half-angle templates to the charged row and the
difference of the two zero rows. The two original phases remain independent. -/
theorem determinant (q : E → Charge I) (hA : ∀ e, 0 ≤ A e)
    (a b : E → Circle) (p : Charge I) :
    let d := (partition q A (a*b) + partition q A (a/b)) * partition q A 1 -
      2 * partition q A a * partition q A b
    0 ≤ d ∧
    (cosine q A (a*b) p * cosine q A 1 p -
      (cosine q A a p * cosine q A b p - sine q A a p * sine q A b p)) ^ 2 ≤
      partition q A (a*b) * cosine q A 1 (p ^ 2) * d := by
  intro d
  obtain ⟨⟨z,w⟩,h⟩ := doubleAngles_surjective E (b,a)
  have ha : z * w = a := congrArg Prod.snd h
  have hb : z / w = b := congrArg Prod.fst h
  have hz : z * z = a * b := by
    rw [← ha, ← hb, mul_comm (z*w), mul_comm z w, ← mul_assoc, div_mul_cancel]
  have hw : w * w = a / b := by
    rw [← ha, ← hb, div_div_eq_mul_div, mul_assoc, mul_div_cancel_left]
  have hd : pair q A z z 1 1 - pair q A z w 1 1 -
      (pair q A w z 1 1 - pair q A w w 1 1) = d := by
    rw [pair_comm q A w z, pair_zero q hA, pair_zero q hA, pair_zero q hA,
      div_self', div_self', ha, hb, hz, hw]
    unfold d
    ring
  have he : pair q A z z (p^2) 1 - pair q A z w (p^2) 1 =
      cosine q A (a*b) p * cosine q A 1 p -
      (cosine q A a p * cosine q A b p - sine q A a p * sine q A b p) := by
    have hs : sine q A 1 p = 0 := imaginary_zero q A p
    rw [pair_twice q hA, pair_twice q hA, div_self', hz, ha, hb, hs]
    ring
  obtain ⟨hn,hL⟩ := difference q A z w (p ^ 2)
  rw [hd] at hn
  rw [hd,he] at hL
  refine ⟨hn,hL.trans (mul_le_mul_of_nonneg_right ?_ hn)⟩
  rw [← hz]
  exact pair_diagonal q hA z _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram
end
