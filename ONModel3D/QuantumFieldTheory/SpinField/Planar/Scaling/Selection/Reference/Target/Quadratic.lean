module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Input
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common source interval for the entire target trajectory.
Two factors of the source scale absorb the unrestricted norm of the
linear step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target

open Tuning

variable {r C L M u ρ ε q : ℝ} {m j : ℕ}

/-- The target itself needs no decay in the forward layer index. -/
theorem relax (h : Bounds r C L M u ρ ε) : Bounds r C L M u 1 ε where
  regular := h.regular
  linear := h.linear
  initial := h.initial
  source := h.source
  shrink := h.shrink
  decay := zero_le_one
  bounded := le_rfl
  amplitude := h.amplitude
  radius := h.radius
  small := h.small
  start := h.start
  propagate := h.propagate.trans (mul_le_mul_of_nonneg_left h.bounded h.initial)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem size_of_error {Y y : E} (hy : ‖y‖ ≤ (C-1)*q) (he : ‖Y-y‖ ≤ q) : ‖Y‖ ≤ C*q := by
  have h := (norm_le_norm_sub_add Y y).trans (add_le_add he hy)
  linarith only [h]

theorem second_step {T : E → F} {D : E → E →L[ℝ] F} {Y y : E}
    (h : Regular T D r C) (ht : T 0 = 0) (hl : ‖D 0‖ ≤ L)
    (hy : ‖y‖ ≤ (C-1)*q) (he : ‖Y-y‖ ≤ q) (hr : (2*C+1)*q ≤ r) :
    ‖T Y - D 0 y‖ ≤ (L+1) * ‖Y-y‖ + cost C*q^2 := by
  have hc := h.nonneg
  have hq := (norm_nonneg _).trans he
  have hs : C*q ≤ r := by linarith [mul_nonneg hc hq]
  have hm := h.taylor (B := 0) (by simpa using h.radius) (size_of_error hy he) hs
  simp only [remainder, zero_add, ht, sub_zero] at hm
  have hd := ((D 0).le_opNorm (Y-y)).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  rw [show T Y - D 0 y = D 0 (Y-y) + (T Y - D 0 Y) by rw [map_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add hd hm).trans (add_le_add
    (mul_le_mul_of_nonneg_right (by linarith : L ≤ L+1) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg q))))
  rw [← pow_succ', cost]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ C*(2*C+1)*C)).trans
    (le_add_of_nonneg_right (by positivity))

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Y y : ∀ i, V i}

theorem quadratic (h : Bounds r C L M u ρ ε)
    (h0 : ‖Y 0-y 0‖ ≤ M * size ε u m 0 ^ 2)
    (hy : ∀ i ≤ m, ‖y i‖ ≤ (C-1) * size ε u m i)
    (ht : ∀ i < m, ∃ (T : V i → V (i+1)) (D : V i → V i →L[ℝ] V (i+1)),
      Regular T D r C ∧ T 0 = 0 ∧ ‖D 0‖ ≤ L ∧ Y (i+1) = T (Y i) ∧ y (i+1) = D 0 (y i))
    (hj : j ≤ m) :
    ‖Y j‖ ≤ C * size ε u m j ∧ ‖Y j-y j‖ ≤ M * size ε u m j ^ 2 := by
  have hh := relax h
  have he : ‖Y j-y j‖ ≤ M * size ε u m j ^ 2 * 1^j := by
    refine hh.iterate (e := fun i => ‖Y i-y i‖) h0 ?_ hj
    intro i hi hu
    obtain ⟨T,D,hD,hz,hL,ha,hb⟩ := ht i hi
    rw [ha,hb,one_pow,mul_one]
    exact second_step hD hz hL (hy i hi.le) hu (h.small_at m i).1
  exact ⟨size_of_error (hy j hj) (he.trans (hh.small_at m j).2.2), by simpa using he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Target
