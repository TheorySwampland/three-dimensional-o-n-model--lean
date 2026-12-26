module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Pair

/-! Collecting the five contributions to the two-site estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


def pairBudget (n h M z σ U V E F A X : ℝ) : ℝ :=
  z / M * X + h / (z ^ 2 * M ^ 3) * (M ^ 2 * F) +
    h / (z ^ 2 * M ^ 3) * (n + E / M ^ 4) + (M * X + E / M) +
      (h * M * U + M ^ 2 / σ * V + σ * A)

theorem allowance_eq (n h t M z σ U V E F A X δ : ℝ) :
    allowance n h t M z σ U V E F A X δ =
      n * (t / M) + δ + pairBudget n h M z σ U V E F A X := by
  unfold allowance pairBudget
  ring

theorem Geometry.coefficient {u M z t L c : ℝ} {k : ℕ} (g : Geometry u M z t L)
    (hc : c ≤ 148148) (hk : k ≤ 26) : c * L ^ k ≤ L ^ 30 := by
  have hl := g.Lpos
  have h₁ : c ≤ L ^ 2 := by
    linarith only [hc, pow_le_pow_left₀ (by norm_num) g.large 2]
  refine (mul_le_mul_of_nonneg_right h₁ (pow_pos hl k).le).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ g.one (by omega)

variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L) (q : Control d u h M z t L)
include q

theorem Bins.majorant_total {σ U V E F : ℝ} {g : I → I → ℝ} {a : I → ℝ}
    (hs : 0 < σ) (hu : (∑ i, ∑ j, g i j ^ 2) ≤ U) (hv : (∑ i, a i ^ 2) ≤ V)
    (he : (∑ i, b.power i) ≤ E) (hf : (∑ i, ∑ j, b.defect i j ^ 2) ≤ F) :
    total h (b.majorant g a z t σ) ≤ L ^ 30 *
      pairBudget (Fintype.card I) h M z σ U V E F (∑ i, d.A i) (tail M d.x) := by
  have hU := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg (g i j)).trans hu
  have hV := (Finset.sum_nonneg fun i _ => sq_nonneg (a i)).trans hv
  have hE := (Finset.sum_nonneg fun i _ => b.power_nonneg i).trans he
  have hF := (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    sq_nonneg (b.defect i j)).trans hf
  have hA := Finset.sum_nonneg (s := Finset.univ) fun i _ => q.basic.A_nonneg i
  have hX := tail_nonneg M d.x
  have hm := q.Mpos
  have hz := q.zpos
  have hh := q.hpos
  unfold Bins.majorant
  rw [total_add, total_add, total_add, total_add, pairBudget]
  rw [mul_add (L ^ 30), mul_add (L ^ 30), mul_add (L ^ 30), mul_add (L ^ 30)]
  refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_
  · refine q.tiny_sum.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa only [pow_one] using q.coefficient (by norm_num : (8 : ℝ) ≤ 148148)
      (by decide : 1 ≤ 26)
  · exact (b.fault_total q hf).trans (mul_le_mul_of_nonneg_right
      (q.coefficient (by norm_num) (by decide)) (by positivity))
  · exact (b.failed_total q he).trans (mul_le_mul_of_nonneg_right
      (q.coefficient (by norm_num) (by decide)) (by positivity))
  · exact (b.atypical_total q he).trans (mul_le_mul_of_nonneg_right
      (q.coefficient (by norm_num) (by decide)) (by positivity))
  · refine (b.regular_total q hs hu hv).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa only [pow_zero, mul_one] using q.coefficient (by norm_num : (1152 : ℝ) ≤ 148148)
      (by decide : 0 ≤ 26)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
