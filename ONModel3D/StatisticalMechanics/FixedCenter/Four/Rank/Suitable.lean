module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Schedule.Limit

/-! The numerical hypotheses on dyadic scales are uniform over
the magnetization powers between one and eight fifths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank

open Filter PhaseDiagram Moderate
open Finset
open scoped Topology

open Upper (probability slack)

private theorem room {u α M : ℝ} (hu : 0 < u) (hu' : u ≤ 1/4) (ha : α ≤ 1.6)
    (hm : u^α ≤ M) : 4 * slack u ^ 5 / M ^ 2 ≤ 1 / √(probability u α) := by
  have hp : 0 < probability u α := Real.rpow_pos_of_pos hu _
  have hm' := (Real.rpow_pos_of_pos hu α).trans_le hm
  have hw : slack u ^ 5 * √(probability u α) ≤ u * (u^α)^2 := by
    rw [slack, probability, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hu.le,
      ← Real.rpow_mul hu.le, ← Real.rpow_add hu, ← Real.rpow_mul_natCast hu.le]
    conv_rhs => lhs; rw [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    apply Real.rpow_le_rpow_of_exponent_ge hu (by linarith)
    norm_num
    linarith only [ha]
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hw (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [← mul_assoc]
  exact (mul_le_of_le_one_left (sq_nonneg _) (by linarith only [hu'])).trans
    (pow_le_pow_left₀ (Real.rpow_nonneg hu.le _) hm _)

private theorem count {u α : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (ha : α ∈ Set.Icc (1 : ℝ) 1.6)
    (hl : 7 * |Real.log u| + Real.log 2 ≤ Real.log 2 * slack u)
    (j : ℕ) (hj : (2 : ℝ)^j ≤ 1 / √(probability u α)) : (j : ℝ) + 1 ≤ slack u := by
  have hlog := Real.log_le_log (by positivity) hj
  have hp : 0 < probability u α := Real.rpow_pos_of_pos hu _
  rw [Real.log_pow, Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_sqrt hp.le,
    probability, Real.log_rpow hu] at hlog
  have hn := Real.log_nonpos hu.le hu'
  rw [abs_of_nonpos hn] at hl
  apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  nlinarith only [hl, hlog, mul_nonneg (sub_nonneg.mpr ha.1) (neg_nonneg.mpr hn), hn]

theorem suitable : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ α ∈ Set.Icc (1 : ℝ) 1.6,
    ∀ M : ℝ, u^α ≤ M → M ≤ 2 * u^α → Suitable (probability u α) (slack u) M := by
  have hε : (0:ℝ) < 0.0001 := by norm_num
  have h₀ := Five.Schedule.pow_zero hε
  have h₁ := ((tendsto_log_mul_rpow_nhdsGT_zero hε).abs.const_mul 7).add
    (h₀.const_mul (Real.log 2))
  simp only [abs_zero, mul_zero, zero_add] at h₁
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_le_nhds (by norm_num : (0:ℝ) < 1 / 4)),
    h₀.eventually_le_const (by norm_num : (0:ℝ) < 1 / 1024),
    h₁.eventually_le_const (Real.log_pos (by norm_num : (1:ℝ) < 2))] with u hu hu' hs ht
  change 0 < u at hu
  have he : slack u = (u ^ (0.0001:ℝ))⁻¹ := Real.rpow_neg hu.le _
  have hs' : 1024 ≤ slack u := by
    rw [he, ← one_div, le_div_iff₀ (by positivity)]
    linarith only [hs]
  have ht' : 7 * |Real.log u| + Real.log 2 ≤ Real.log 2 * slack u := by
    rw [he, ← div_eq_mul_inv, le_div_iff₀ (by positivity), add_mul]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hu _), ← mul_assoc] at ht
    exact ht
  intro α ha M hm hm'
  have hu1 : u ≤ 1 := by linarith only [hu']
  refine ⟨Real.rpow_pos_of_pos hu _, Real.rpow_le_one hu.le hu1 (by linarith only [ha.2]), hs',
    (Real.rpow_pos_of_pos hu _).trans_le hm, ?_, room hu hu' ha.2 hm, count hu hu1 ha ht'⟩
  have hm1 : u ^ α ≤ u := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu hu1 ha.1
  linarith only [hm', hm1, hu']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank
end
