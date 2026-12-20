module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Star
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Positive

/-! Positive weights in the two expansions of continuity/star.md, lines 15–28.
The six diagonal terms are indexed by directions, independently of whether
their endpoints coincide. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open MeasureTheory QuantumFieldTheory.SpinField.Critical
open scoped InnerProductSpace

private theorem field_sq_sub {N : ℕ+} (L : Side) (β t : ℝ) (η : Cube L → Spin N) :
    ‖field L β η‖^2 - 6 * t =
      ∑ e : Ray × Ray, (β^2 - if e.1 = e.2 then t else 0) *
        ⟪(η (endpoint L e.1)).val, (η (endpoint L e.2)).val⟫_ℝ := by
  have hcard : (6 : ℝ) * t = ∑ _ : Ray, t := by
    simp [show Fintype.card Ray = 6 by decide]
  rw [Fintype.sum_prod_type (α₁ := Ray) (α₂ := Ray), ← real_inner_self_eq_norm_sq, field,
    sum_inner, hcard, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  simp only [sub_mul, Finset.sum_sub_distrib, real_inner_smul_left, real_inner_smul_right,
    ← mul_assoc, sq, ite_mul, zero_mul]
  simp [norm_eq_of_mem_sphere]

private theorem pos_rest (N : ℕ+) (L : Side) {β : ℝ} (hb : 0 ≤ β) :
    Pos (fun η : Cube L → Spin N => Real.exp (rest L β η)) := by
  intro n l x
  exact integral_monomial_exp_nonneg (E := Cube L × Fin 3) Prod.fst
    (fun e => e.1 + project L (Pi.single e.2 1))
    (fun e => if e.1 = 0 ∨ e.1 + project L (Pi.single e.2 1) = 0 then 0 else β)
    (fun e => by split <;> first | exact hb | exact le_rfl)
    (rest_continuous N L β) (fun _ => rfl) l x

private theorem pos_power (N : ℕ+) (L : Side) {β t : ℝ} (hb : 0 ≤ β) (ht : t ≤ β^2)
    (y : Cube L) (k : ℕ) :
    Pos (fun η : Cube L → Spin N => (Real.exp (rest L β η) * ⟪field L β η, (η y).val⟫_ℝ) *
      (‖field L β η‖^2 - 6 * t)^k) := by
  induction k with
  | zero =>
    intro n l x
    have h := Pos.combination (pos_rest N L hb) (rest_continuous N L β).rexp
      (endpoint L) (fun _ => y) (fun _ => β) (fun _ => hb) l x
    simpa only [pow_zero, mul_one, field, sum_inner, real_inner_smul_left,
      mul_comm (Real.exp _)] using h
  | succ k ih =>
    let G (η : Cube L → Spin N) :=
      (Real.exp (rest L β η) * ⟪field L β η, (η y).val⟫_ℝ) * (‖field L β η‖^2 - 6 * t)^k
    have hc : Continuous G :=
      ((rest_continuous N L β).rexp.mul ((field_continuous N L β).inner (𝕜 := ℝ)
        (continuous_subtypeVal.comp (continuous_apply y)))).mul
        ((((field_continuous N L β).norm.pow 2).sub continuous_const).pow k)
    have he (η : Cube L → Spin N) :
        (Real.exp (rest L β η) * ⟪field L β η, (η y).val⟫_ℝ) *
          (‖field L β η‖^2 - 6 * t)^(k+1) =
        (‖field L β η‖^2 - 6 * t) * G η := by
      rw [pow_succ, ← mul_assoc, mul_comm]
    simp_rw [he, field_sq_sub L β t]
    intro n l x
    exact ih.combination hc (fun e : Ray × Ray => endpoint L e.1)
      (fun e => endpoint L e.2) (fun e => β^2 - if e.1 = e.2 then t else 0)
      (fun _ => sub_nonneg.mpr (by split <;> first | exact ht | exact sq_nonneg _)) l x

theorem power_nonneg (N : ℕ+) (L : Side) {β : ℝ} (hb : 0 ≤ β) (y : Cube L) (k : ℕ) :
    0 ≤ ∫ η, (Real.exp (rest L β η) * ⟪field L β η, (η y).val⟫_ℝ) *
      (‖field L β η‖^2 - 6 * β^2)^k ∂spinProduct N (Cube L) :=
  Pos.integral (pos_power N L hb le_rfl y k)

theorem unshifted_power_nonneg (N : ℕ+) (L : Side) {β : ℝ} (hb : 0 ≤ β) (y : Cube L) (k : ℕ) :
    0 ≤ ∫ η, (Real.exp (rest L β η) * ⟪field L β η, (η y).val⟫_ℝ) *
      (‖field L β η‖^2)^k ∂spinProduct N (Cube L) := by
  simpa only [mul_zero, sub_zero] using Pos.integral (pos_power N L hb (sq_nonneg β) y k)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
end
