module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Passage.Definition

/-! The first negative leg that reaches the exterior consumes one
factor at radius δ. Only the remaining negative legs pay at radius u.
If there is no negative leg the expense vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring

open Replica

private theorem expense_scale (d : ℕ) (T s r A B : ℝ) (m l q : ℕ) :
    s ^ (m+l) * Gate.expense d T r A B m l q =
      Gate.expense d T (s*r) (s*A) (s*B) m l q := by
  cases l with
  | zero => simp [Gate.expense, Gate.cost]
  | succ l =>
    simp only [Gate.expense, Gate.cost, Nat.succ_sub_one, pow_add, pow_succ, mul_pow]
    ring

theorem scaled_expense (z : UnitFn) (n d : ℕ) (T Δ δ u : ℝ) (m l q : ℕ) :
    spinUnit z n ^ (m+l) * Gate.expense d T (rightUnit z Δ n δ) (leftUnit z n)
      (rightUnit z Δ n u) m l q = toll d T Δ δ u m l q := by
  rw [expense_scale]
  simp only [rightUnit, ← mul_assoc (spinUnit z n), spinUnit_mul_leftUnit, toll]

theorem toll_factor (d : ℕ) (T Δ δ u : ℝ) (m l q : ℕ) :
    toll d T Δ δ u m l q =
      toll d T Δ 1 1 m l q * factor Δ δ * factor Δ u ^ (l-1) := by
  have ho : factor Δ 1 = 1 := by simp [factor]
  simp only [toll, Gate.expense, Gate.cost, ho, mul_one, mul_pow]
  ring

theorem toll_nonneg {d : ℕ} {T Δ δ u : ℝ} {m l q : ℕ}
    (hT : 0 ≤ T) (hδ : 0 < δ) (hu : 0 < u) : 0 ≤ toll d T Δ δ u m l q := by
  have hc : 0 ≤ Layer.cap T := mul_nonneg (sq_nonneg _) hT
  have hg := Layer.growth_pos hc
  have hd := factor_pos Δ hδ
  have hr := factor_pos Δ hu
  unfold toll Gate.expense Gate.cost Gate.fee
  positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
