module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift.Size
public import MaximalCorrelation.Curvature

/-! The two estimates in one frame, ward/flux/cone.md: the difference of one step along the
normal after `l` steps has norm at most `1 / (2 l + 1)`, and a self-adjoint combination is
bounded by the growth of the moments of its powers, with no loss from the observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift

open MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {k : ℤ}
  {F G : SpinConfiguration N → ℝ} {B : Shifts}

theorem form_pow (F G : SpinConfiguration N → ℝ) (m : ℕ) :
    form ν n k F (act (tau n.v ^ m) G) = form ν n (k - m) F G := by
  rw [← tau_nsmul, act_tau, form, form]
  refine integral_congr_ae (.of_forall fun σ => congrArg (F _ * ·) (congrArg G ?_))
  funext x
  have h2 : m • (2:ℤ) = m * 2 := nsmul_eq_mul _ _
  simp only [Function.comp_apply, Normal.mirror, map_add, map_nsmul, n.ht_v, h2]
  congr 1
  rw [← natCast_zsmul n.v]
  module

theorem turn_normal (n : Normal) : turn n n.v = n.v := by
  rw [turn, n.ht_v]
  module

theorem adjoint_normal (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal) :
    Adjoint ν n (tau n.v) (tau n.v) := by
  simpa only [turn_normal] using Adjoint.tau hr n n.v

/-- The reflected form without the product of the means. -/
theorem form_pair (hr : IsReflectionPositiveState ν.toMeasure) (h : Above n k F) (m : ℕ) :
    form ν n (k - m) F F = n.pair ν.toMeasure k F F m + (∫ σ, F σ ∂ν.toMeasure) ^ 2 := by
  obtain ⟨S, hS, -⟩ := h.local ν
  have ht := n.mirror_preserving hr (k - m)
  have he := integral_preserving ht h.continuous
  have hm : MemLp (fun σ => F (σ ∘ n.mirror (k - m))) 2 ν.toMeasure :=
    hS.memLp.comp_measurePreserving ht
  rw [Normal.pair, ProbabilityTheory.covariance_eq_sub hS.memLp hm, he, sq, sub_add_cancel]
  rfl

/-- One step along the normal after `l` steps. -/
theorem step (hr : IsReflectionPositiveState ν.toMeasure) (n : Normal) (l : ℕ) :
    IsBound ν n ((tau n.v - 1) * tau n.v ^ l) (1 / (2 * l + 1)) := by
  have hv : IsBound ν n (tau n.v) 1 := .tau hr (by rw [n.ht_v]; norm_num)
  have hc := (hv.sub hr .one).mul (hv.pow zero_le_one l) (by norm_num)
  refine ⟨hc.above, fun {k F} h => size_le hr (hc.above h) (mul_nonneg (by positivity) size_nonneg) ?_⟩
  obtain ⟨S, hS, hs⟩ := h.local ν
  have ha : Adjoint ν n ((tau n.v - 1) * tau n.v ^ l) ((tau n.v - 1) * tau n.v ^ l) :=
    ((adjoint_normal hr n).sub hr .one).mul ((adjoint_normal hr n).pow l)
  have e1 : (tau n.v - 1) * tau n.v ^ l * ((tau n.v - 1) * tau n.v ^ l) =
      tau n.v ^ (2 * l) - 2 • tau n.v ^ (2 * l + 1) + tau n.v ^ (2 * l + 2) := by
    rw [two_nsmul]
    ring
  have hF := h.continuous
  have hp (m : ℕ) := continuous_act (tau n.v ^ m) hF
  have e2 : form ν n k (act ((tau n.v - 1) * tau n.v ^ l) F) (act ((tau n.v - 1) * tau n.v ^ l) F) =
      n.pair ν.toMeasure k F F (2 * l) - 2 * n.pair ν.toMeasure k F F (2 * l + 1) +
        n.pair ν.toMeasure k F F (2 * l + 2) := by
    rw [ha hF (continuous_act _ hF), ← act_mul, e1, form_comm hr hF (continuous_act _ hF)]
    have e3 : act (tau n.v ^ (2 * l) - 2 • tau n.v ^ (2 * l + 1) + tau n.v ^ (2 * l + 2)) F =
        act (tau n.v ^ (2 * l)) F + (-2 : ℝ) • act (tau n.v ^ (2 * l + 1)) F +
          act (tau n.v ^ (2 * l + 2)) F := by
      simp only [map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply]
      module
    rw [e3, form_add_left ((hp _).add ((hp _).const_smul _)) (hp _) hF,
      form_add_left (hp _) ((hp _).const_smul _) hF, form_smul_left, form_comm hr (hp _) hF,
      form_comm hr (hp _) hF, form_comm hr (hp _) hF, form_pow, form_pow, form_pow,
      form_pair hr h, form_pair hr h, form_pair hr h]
    ring
  have h1 := le_of_abs_le (n.pair_second_diff_le hr S.finite_toSet hs S.finite_toSet hs hS hS (2 * l))
  have h2 := n.pair_nonneg hr S.finite_toSet hs hS 0
  have h3 : n.pair ν.toMeasure k F F 0 ≤ form ν n k F F := by
    have h4 := form_pair hr h 0
    rw [Nat.cast_zero, sub_zero] at h4
    rw [h4]
    exact le_add_of_nonneg_right (sq_nonneg _)
  rw [Real.sqrt_mul_self h2] at h1
  rw [e2, mul_pow, size_sq hr h, div_pow, one_pow, one_div_mul_eq_div]
  push_cast at h1
  exact h1.trans (div_le_div_of_nonneg_right h3 (by positivity))

/-- The moments of the powers of a self-adjoint combination bound its form. -/
theorem iterate (hr : IsReflectionPositiveState ν.toMeasure)
    (hB : ∀ {k F}, Above (N := N) n k F → Above n k (act B F)) (hs : Adjoint ν n B B)
    (h : Above n k F) {C θ : ℝ} (hθ : 0 ≤ θ)
    (hb : ∀ᶠ m : ℕ in atTop, form ν n k F (act (B ^ m) F) ≤ C * θ ^ m) :
    form ν n k F (act B F) ≤ θ * form ν n k F F := by
  have hp (m : ℕ) : Above n k (act (B ^ m) F) := by
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [pow_succ', act_mul]
      exact hB ih
  set b := fun m : ℕ => form ν n k F (act (B ^ m) F) with hbd
  have hc (m : ℕ) : b m ^ 2 ≤ b 0 * b (2 * m) := by
    have h1 := form_sq_le hr h (hp m)
    rw [(hs.pow m) h.continuous (continuous_act _ h.continuous), ← act_mul, ← pow_add, ← two_mul] at h1
    simpa [hbd] using h1
  have hb0 : b 0 = form ν n k F F := by simp [hbd]
  have hb1 : b 1 = form ν n k F (act B F) := by simp [hbd]
  rw [← hb1, ← hb0]
  have h0 : 0 ≤ b 0 := by
    rw [hb0]
    exact form_nonneg hr h
  by_contra! hlt
  have hpos : 0 < b 1 := (mul_nonneg hθ h0).trans_lt hlt
  have h0' : 0 < b 0 := by
    refine h0.lt_of_ne fun h2 => ?_
    have h3 := hc 1
    rw [← h2, zero_mul] at h3
    exact absurd h3 (not_le.mpr (pow_pos hpos 2))
  set r := b 1 / b 0 with hrd
  have hr0 : 0 < r := div_pos hpos h0'
  have hθr : θ < r := (lt_div_iff₀ h0').mpr hlt
  have hg (i : ℕ) : b 0 * r ^ 2 ^ i ≤ b (2 ^ i) := by
    induction i with
    | zero => simp [hrd, mul_div_cancel₀ _ h0'.ne']
    | succ i ih =>
      have h3 := (pow_le_pow_left₀ (by positivity) ih 2).trans (hc (2 ^ i))
      rw [← pow_succ'] at h3
      refine le_of_mul_le_mul_left ?_ h0'
      refine le_trans (le_of_eq ?_) h3
      rw [mul_pow, ← pow_mul, ← pow_succ]
      ring
  have ht : Tendsto (fun i : ℕ => C * (θ / r) ^ 2 ^ i) atTop (𝓝 (C * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ hr0.le)
      ((div_lt_one hr0).mpr hθr)).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul C
  have he : ∀ᶠ i : ℕ in atTop, b 0 ≤ C * (θ / r) ^ 2 ^ i := by
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually hb] with i hi
    rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hr0 _)]
    exact (hg i).trans hi
  have := ge_of_tendsto ht he
  rw [mul_zero] at this
  exact absurd this (not_le.mpr h0')

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Shift
end
