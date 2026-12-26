module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Definition
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! The two factorials give a summable product bound on every bounded
set of the two complex parameters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil

variable {c : Data} {C r : ℝ}

theorem summable_majorant (hC : 0 ≤ C) (hr : 0 ≤ r) :
    Summable (fun n : ℕ × ℕ =>
      (C*r) ^ n.1 / n.1.factorial * ((C*r) ^ n.2 / n.2.factorial)) :=
  (Real.summable_pow_div_factorial (C*r)).mul_of_nonneg
    (Real.summable_pow_div_factorial (C*r)) (fun _ => by positivity) (fun _ => by positivity)

theorem Bound.term_le (h : Bound c C) (hC : 0 ≤ C) {p : ℂ × ℂ} (hp : ‖p‖ ≤ r)
    (n : ℕ × ℕ) : ‖term c p n‖ ≤
      (C*r) ^ n.1 / n.1.factorial * ((C*r) ^ n.2 / n.2.factorial) := by
  have hr := (norm_nonneg p).trans hp
  have hu := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le p).trans hp) n.1
  have hv := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le p).trans hp) n.2
  simp only [term, norm_mul, norm_pow]
  refine (mul_le_mul (mul_le_mul (h _ _) hu (by positivity) (by positivity))
    hv (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, mul_pow]
  ring

theorem Bound.summable (h : Bound c C) (hC : 0 ≤ C) (p : ℂ × ℂ) :
    Summable (term c p) :=
  (summable_majorant hC (norm_nonneg p)).of_norm_bounded (h.term_le hC le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil
