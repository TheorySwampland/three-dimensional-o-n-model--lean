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

theorem scaled_expense_at (z : UnitFn) (n d : ℕ) (T : ℝ) (Γ : Gauge) (δ u : ℝ) (m l q : ℕ) :
    spinUnit z n ^ (m+l) * Gate.expense d T (rightUnitAt z Γ n δ) (leftUnit z n)
      (rightUnitAt z Γ n u) m l q = tollAt d T Γ δ u m l q := by
  rw [expense_scale]
  simp only [rightUnitAt, ← mul_assoc (spinUnit z n), spinUnit_mul_leftUnit, tollAt]

/-- The coefficient is the expense at unit rates. An arbitrary gauge
can have a nonunit rate at radius one. -/
theorem toll_factor_at (d : ℕ) (T : ℝ) (Γ : Gauge) (δ u : ℝ) (m l q : ℕ) :
    tollAt d T Γ δ u m l q =
      toll d T 0 1 1 m l q * Γ.rate δ * Γ.rate u ^ (l-1) := by
  have ho : factor 0 1 = 1 := by simp [factor]
  simp only [tollAt, toll, Gate.expense, Gate.cost, ho, mul_one, mul_pow]
  ring

theorem toll_nonneg_at {d : ℕ} {T : ℝ} {Γ : Gauge} {δ u : ℝ} {m l q : ℕ}
    (hT : 0 ≤ T) (hδ : 0 < δ) (hu : 0 < u) : 0 ≤ tollAt d T Γ δ u m l q := by
  have hc : 0 ≤ Layer.cap T := mul_nonneg (sq_nonneg _) hT
  have hg := Layer.growth_pos hc
  have hd := Γ.pos hδ
  have hr := Γ.pos hu
  unfold tollAt Gate.expense Gate.cost Gate.fee
  positivity

theorem scaled_expense (z : UnitFn) (n d : ℕ) (T Δ δ u : ℝ) (m l q : ℕ) :
    spinUnit z n ^ (m+l) * Gate.expense d T (rightUnit z Δ n δ) (leftUnit z n)
      (rightUnit z Δ n u) m l q = toll d T Δ δ u m l q :=
  scaled_expense_at z n d T (homogeneous Δ) δ u m l q

theorem toll_factor (d : ℕ) (T Δ δ u : ℝ) (m l q : ℕ) :
    toll d T Δ δ u m l q =
      toll d T Δ 1 1 m l q * factor Δ δ * factor Δ u ^ (l-1) := by
  rw [show toll d T Δ 1 1 m l q = toll d T 0 1 1 m l q by simp [toll, factor]]
  exact toll_factor_at d T (homogeneous Δ) δ u m l q

theorem toll_nonneg {d : ℕ} {T Δ δ u : ℝ} {m l q : ℕ}
    (hT : 0 ≤ T) (hδ : 0 < δ) (hu : 0 < u) : 0 ≤ toll d T Δ δ u m l q :=
  toll_nonneg_at (Γ := homogeneous Δ) hT hδ hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring
