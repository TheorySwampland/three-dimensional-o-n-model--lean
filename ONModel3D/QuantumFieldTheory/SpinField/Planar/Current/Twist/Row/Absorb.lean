module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Budget

/-! Absorb the enlarged hits first and the weighted terminal mass
second. The resulting moment bound is three times the true magnetic
reading for every finite graph satisfying the local comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics.Susceptibility.Average

def rate (L : ℕ) (C : ℝ) : ℝ := min 1 (12 * Real.exp 2 * cost L * (1+C))⁻¹

theorem rate_pos (L : ℕ) {C : ℝ} (hC : 0 ≤ C) : 0 < rate L C := by
  have hk := cost_pos L
  unfold rate
  positivity

private theorem absorb {U M C H P δ : ℝ} {L : ℕ}
    (hU : 0 < U) (hM : 0 ≤ M) (hC : 0 ≤ C) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hδ : δ * cost L ≤ 1/2)
    (hu : U * (H-M) ≤ 3 * rate L C * Real.exp 2 * P)
    (hp : P ≤ cost L * U * (M + C * H) + δ * (cost L * P)) :
    H ≤ 3 * M := by
  have hk := cost_pos L
  have hc := rate_pos L hC
  have h₁ : P ≤ 2 * (cost L * U * (M + C * H)) := by
    linarith only [hp, mul_le_mul_of_nonneg_right hδ hP]
  have h₂ : rate L C * (12 * Real.exp 2 * cost L * (1+C)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]
    exact min_le_right _ _
  have h₃ : M + C * H ≤ (1+C) * (M+H) := by linarith only [hH,mul_nonneg hC hM]
  have h₄ := hu.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₅ := mul_le_mul_of_nonneg_left h₃
    (show 0 ≤ 12 * rate L C * Real.exp 2 * cost L * U by positivity)
  apply le_of_mul_le_mul_left _ hU
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_right h₂ (mul_nonneg hU.le (add_nonneg hM hH))]

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {R : Rotor V E} {x : V} {C δ : ℝ} {L t : ℕ} {d : V → ℕ} {B S T : V → Finset V}

theorem Cover.bound (h : Cover d t L B S T) (hd : Neighbor R d) (hs : 1 ≤ t)
    (hx : d x = 0) (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hb : δ * cost L ≤ 1/2)
    (hl : ∀ z, hit R (B z) x ≤ (∑ y ∈ S z, due R x C y) + δ * hit R (S z) x) :
    bill d (rate L C / t) (fun y => endpoint R x y 1) ≤ 3 * R.M x 1 := by
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hs
  have ha := (div_pos (rate_pos L hC) ht).le
  have he := div_mul_cancel₀ (rate L C) ht.ne'
  have hr := he.le.trans (min_le_left _ _)
  have hu := bill_cross R ha hr hs hd hx h.count h.near
  rw [he] at hu
  exact absorb (pow_pos ht 3) (R.M_nonneg x 1) hC
    (bill_nonneg fun _ => endpoint_nonneg R zero_le_one _ _)
    (bill_nonneg fun _ => hit_nonneg R _ _) hb hu (h.small ha hr hs hx hC hδ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
