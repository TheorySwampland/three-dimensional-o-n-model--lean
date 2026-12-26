module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Left

/-! Both shell estimates use a single constant. On the outer shell,
evaluate the left estimate at equal radii and keep the factor
`(t/q)^α` from the remaining width ratio. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision Estimate

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α H C : ℝ}

theorem budget (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C) (hH : 1 ≤ H) :
    ∃ B : ℝ, Budget Δ α H C B := by
  obtain ⟨A,hA,hl⟩ := left_fee h hb hH
  have hs : 1 ≤ 2 * spread H := one_le_mul_of_one_le_of_one_le one_le_two (spread_one hH)
  have hB : A ≤ A * (2 * spread H)^α :=
    le_mul_of_one_le_right (zero_le_one.trans hA) (Real.one_le_rpow hs h.pos.le)
  refine ⟨_,hA.trans hB,?_,?_⟩
  · intro p s P hP hr
    exact (hl hP hr).trans (mul_le_mul_of_nonneg_right hB (fee_pos Δ α hP.pos hr).le)
  · intro t q Q hQ ht
    have hs' := zero_le_one.trans hs
    have hq := (div_pos ht hQ.pos).le
    have hr : 2 * spread H * cut H t / cut H q = 2 * spread H * (t/q) := by
      rw [mul_div_assoc, cut, cut, div_div_div_cancel_right₀ (by positivity : 2*H ≠ 0)]
    change left Δ α C (cut H q) Q * (2 * spread H * cut H t / cut H q)^α ≤ _
    rw [hr, Real.mul_rpow hs' hq]
    refine (mul_le_mul_of_nonneg_right (hl hQ hQ.pos) (mul_nonneg
      (Real.rpow_nonneg hs' α) (Real.rpow_nonneg hq α))).trans_eq ?_
    unfold fee
    rw [div_self hQ.pos.ne', Real.one_rpow, mul_one]
    ac_rfl

theorem right_fee (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C) (hH : 1 ≤ H) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {t q : ℝ} {Q : Pair}, Shell H q Q → 0 < t →
      right Δ α C (spread H) (cut H t) (cut H q) Q ≤ B * fee Δ α t q := by
  obtain ⟨B,hB⟩ := budget h hb hH
  exact ⟨B,hB.1,hB.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
