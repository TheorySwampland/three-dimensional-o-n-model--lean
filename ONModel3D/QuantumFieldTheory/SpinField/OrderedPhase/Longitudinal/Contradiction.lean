module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

/-! The cubic and quartic moment calculation in the rank-two case.
The recurrences need only hold on an infinite set of angles, for example
a nonempty open interval. The sphere identities then force a contradiction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Polynomial

variable {N m a₂ a₃ a₄ b e : ℝ} {I : Set ℝ}

/-- Here `x₂, x₃, x₄, y₂, y₄` are the corresponding moments and `s` is
the mixed moment of the two squares. The last term in `hy₂` collects
the other transverse coordinates. -/
theorem sphere_coefficient_identities {x₂ x₃ x₄ y₂ y₄ s : ℝ}
    (hx : m = x₃ + (N - 1) * b) (hx₂ : x₂ = x₄ + (N - 1) * s)
    (hy₂ : y₂ = s + y₄ + (N - 2) * (y₄ / 3))
    (ha₂ : a₂ = x₂ - y₂) (ha₃ : a₃ = x₃ - 3 * b)
    (ha₄ : a₄ = x₄ - 6 * s + y₄) (he : e = s - y₄ / 3) :
    m - a₃ = (N + 2) * b ∧ a₂ - a₄ = (N + 4) * e := by
  constructor
  · rw [hx,ha₃]
    ring
  · rw [ha₂,ha₄,hx₂,hy₂,he]
    ring

theorem coefficients_of_recurrence (hI : I.Infinite)
    (h₂ : ∀ c ∈ I, (6 * a₃ * c) / 3 = a₂ / m * (2 * a₂ * c))
    (h₃ : ∀ c ∈ I, (12 * a₄ * c^2 + 12 * e) / 4 = a₂ / m * (3 * a₃ * c^2 + 3 * b)) :
    a₃ = a₂ / m * a₂ ∧ a₄ = a₂ / m * a₃ ∧ e = a₂ / m * b := by
  have hlin : C a₃ * X = C (a₂ / m * a₂) * X := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hI.mono fun c hc => ?_
    simp only [Set.mem_ofPred_eq,eval_mul,eval_C,eval_X]
    linear_combination (1/2) * h₂ c hc
  have hquad : C a₄ * X^2 + C e = C (a₂ / m * a₃) * X^2 + C (a₂ / m * b) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine hI.mono fun c hc => ?_
    simp only [Set.mem_ofPred_eq,eval_add,eval_mul,eval_C,eval_pow,eval_X]
    linear_combination (1/3) * h₃ c hc
  have he : e = a₂ / m * b := by simpa using congrArg (eval 0) hquad
  refine ⟨?_,?_,he⟩
  · simpa using congrArg (eval 1) hlin
  · simpa [he] using congrArg (eval 1) hquad

theorem recurrence_contradiction (hI : I.Infinite) (hm : 0 < m) (ha₂ : 0 < a₂)
    (ham : a₂ < m)
    (h₂ : ∀ c ∈ I, (6 * a₃ * c) / 3 = a₂ / m * (2 * a₂ * c))
    (h₃ : ∀ c ∈ I, (12 * a₄ * c^2 + 12 * e) / 4 = a₂ / m * (3 * a₃ * c^2 + 3 * b))
    (h9b : m - a₃ = (N + 2) * b) (h9e : a₂ - a₄ = (N + 4) * e) : False := by
  obtain ⟨h3,h4,he⟩ := coefficients_of_recurrence hI h₂ h₃
  have hlt : a₃ < m := h3.trans_lt
    ((mul_lt_of_lt_one_left ha₂ ((div_lt_one hm).mpr ham)).trans ham)
  have hrel : a₂ - a₄ = a₂ / m * (m - a₃) := by
    rw [h4,mul_sub,div_mul_cancel₀ _ hm.ne']
  rw [h9e,h9b,he] at hrel
  have hb : a₂ / m * b = 0 := by linear_combination (1/2) * hrel
  have hb₀ := (mul_eq_zero.mp hb).resolve_left (div_pos ha₂ hm).ne'
  rw [hb₀,mul_zero] at h9b
  exact hlt.ne (sub_eq_zero.mp h9b).symm

/-- The two recurrences need only agree on the open interval where the
rank-two argument supplies their common coefficient. -/
theorem recurrence_contradiction_on_interval {u v : ℝ} (huv : u < v)
    (hm : 0 < m) (ha₂ : 0 < a₂) (ham : a₂ < m)
    (h8 : ∀ c ∈ Set.Ioo u v, (6 * a₃ * c) / 3 = a₂ / m * (2 * a₂ * c) ∧
      (12 * a₄ * c^2 + 12 * e) / 4 = a₂ / m * (3 * a₃ * c^2 + 3 * b))
    (h9 : m - a₃ = (N + 2) * b ∧ a₂ - a₄ = (N + 4) * e) : False :=
  recurrence_contradiction (Set.Ioo_infinite huv) hm ha₂ ham
    (fun c hc => (h8 c hc).1) (fun c hc => (h8 c hc).2) h9.1 h9.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
end
