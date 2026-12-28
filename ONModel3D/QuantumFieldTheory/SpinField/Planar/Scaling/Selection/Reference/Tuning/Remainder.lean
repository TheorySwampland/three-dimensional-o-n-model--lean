module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Regular
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The tuned trajectory, its comparison trajectory and the exact
recursion after removing their different first responses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Source amplitude is included in both linear terms. -/
structure State (E : Type*) where
  X : E
  B : E
  Y : E
  v : E
  y : E

/-- The constant in the quadratic error is allowed to depend on
the block scale. It does not enter the linear growth rate. -/
def cost (C : ℝ) := C^3 + C*(2*C+1)*C + C^4

theorem cost_nonneg {C : ℝ} (hc : 0 ≤ C) : 0 ≤ cost C := by
  unfold cost
  positivity

namespace State

variable (s : State E) {T : E → F} {D : E → E →L[ℝ] F} {r C L q a : ℝ}

def error := s.X - s.B - s.Y - (s.v - s.y)

def next (T : E → F) (D : E → E →L[ℝ] F) : State F :=
  ⟨T s.X, T s.B, T s.Y, D s.B s.v, D 0 s.y⟩

/-- Exact recursion. The derivative difference acts only on the
nonlinear part of the comparison source. -/
theorem identity (ht : T 0 = 0) (D : E → E →L[ℝ] F) :
    (s.next T D).error =
      D s.B s.error + (D s.B - D 0) (s.Y - s.y) +
        (remainder T D s.B (s.X - s.B) - remainder T D s.B s.Y) +
        (remainder T D s.B s.Y - remainder T D 0 s.Y) := by
  simp only [next, error, remainder, sub_apply, add_sub_cancel, zero_add,
    ht, map_sub]
  abel

/-- Information about the zero and first order terms and the comparison
trajectory. The estimate for the full trajectory will be derived. -/
structure Control (s : State E) (r C q a : ℝ) : Prop where
  base : ‖s.B‖ ≤ r
  decay : ‖s.B‖ ≤ C*a
  target : ‖s.Y‖ ≤ C*q
  higher : ‖s.Y - s.y‖ ≤ C*q^2
  response : ‖s.v - s.y‖ ≤ C*q*a

namespace Control

variable {s} (k : s.Control r C q a)
include k

omit [NormedSpace ℝ E] in
theorem shift : ‖s.X - s.B - s.Y‖ ≤ ‖s.error‖ + C*q*a := by
  rw [show s.X - s.B - s.Y = s.error + (s.v - s.y) from (sub_add_cancel _ _).symm]
  exact (norm_add_le _ _).trans (add_le_add le_rfl k.response)

omit [NormedSpace ℝ E] in
theorem size (ha : a ≤ 1) (hh : ‖s.error‖ ≤ q) :
    ‖s.X - s.B‖ ≤ (2*C+1)*q ∧ ‖s.Y‖ ≤ (2*C+1)*q := by
  have hp := (norm_nonneg _).trans k.target
  have hq := (norm_nonneg _).trans hh
  have hs := k.shift.trans (add_le_add hh (mul_le_of_le_one_right hp ha))
  have he := (norm_add_le (s.X - s.B - s.Y) s.Y).trans (add_le_add hs k.target)
  rw [sub_add_cancel] at he
  constructor <;> linarith [k.target]

theorem step (h : Regular T D r C) (ht : T 0 = 0) (hl : ‖D s.B‖ ≤ L)
    (ha : a ≤ 1) (hr : (2*C+1)*q ≤ r) (hq : C*((2*C+1)*q) ≤ 1)
    (hh : ‖s.error‖ ≤ q) :
    ‖(s.next T D).error‖ ≤ (L+1)*‖s.error‖ + cost C*q^2*a := by
  obtain ⟨hx, hy⟩ := k.size ha hh
  have hp := h.nonneg
  have hb := k.base.trans (le_add_of_nonneg_right h.radius)
  have hd := h.derivative hb (Z := 0) (by simpa using add_nonneg h.radius h.radius)
  rw [sub_zero] at hd
  have he := hd.trans (mul_le_mul_of_nonneg_left k.decay hp)
  have h1 : ‖D s.B s.error‖ ≤ L * ‖s.error‖ :=
    ((D s.B).le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have h2 : ‖(D s.B - D 0) (s.Y - s.y)‖ ≤ C*(C*a)*(C*q^2) :=
    ((D s.B - D 0).le_opNorm _).trans (mul_le_mul he k.higher (norm_nonneg _)
      ((norm_nonneg _).trans he))
  have h3 := (h.source k.base hr hy hx).trans
    (mul_le_mul_of_nonneg_left k.shift (mul_nonneg hp ((norm_nonneg _).trans hy)))
  have h4 := (h.background k.base (hy.trans hr)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left k.decay hp)
      (pow_le_pow_left₀ (norm_nonneg _) k.target 2) (sq_nonneg _)
      ((norm_nonneg _).trans he))
  rw [s.identity ht]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h1 h2)) h3)) h4).trans ?_)
  unfold cost
  linarith only [mul_le_mul_of_nonneg_right hq (norm_nonneg s.error)]

end Control

end State

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning
