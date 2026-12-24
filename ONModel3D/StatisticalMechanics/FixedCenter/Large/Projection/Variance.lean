module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Coercivity
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Gram

/-! The variance of a visible polynomial under a homogeneous field and a
potential with small second derivative, center-kernel/projection.md, lines
202–220, and center/transport.md, (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open Filter MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Plane (magnet split energy)
open scoped InnerProductSpace Topology

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {B F : Poly I N}

/-- The square root of the weight. -/
def half (S : Poly I N) : C(I → Spin N, ℝ) :=
  ⟨fun σ => Real.exp (ev S σ / 2), ((continuous_ev S).div_const 2).rexp⟩

theorem inner_half (S : Poly I N) (F G : C(I → Spin N, ℝ)) :
    ⟪lift (half S * F), lift (half S * G)⟫_ℝ = mass S (F * G) := by
  rw [inner_lift, mass_apply]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  have h : Real.exp (ev S σ) = Real.exp (ev S σ / 2) * Real.exp (ev S σ / 2) := by
    rw [← Real.exp_add, add_halves]
  change Real.exp (ev S σ / 2) * F σ * (Real.exp (ev S σ / 2) * G σ) = F σ * G σ * _
  rw [h]
  ring

theorem norm_half_sq (S : Poly I N) (F : C(I → Spin N, ℝ)) :
    ‖lift (half S * F)‖ ^ 2 = mass S (F ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_half, sq]

/-- A bound against all conditional drifts bounds the reading itself. -/
theorem mass_sq_le (hab : a ≠ b) {S : Poly I N} [DecidableEq I] (hS : Coercive a b S)
    (hF : F ∈ visible I a b) (h0 : total S F = 0) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ ψ ∈ visible I a b, mass S (evC F * flux hab S ψ) ≤
      Real.sqrt K * Real.sqrt (mass S (flux hab S ψ ^ 2))) : mass S (evC F ^ 2) ≤ K := by
  choose ψ hψ hn using fun n : ℕ => exists_flux hab hS hF h0 (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  let f := lift (half S * evC F)
  let g (n : ℕ) := lift (half S * flux hab S (ψ n))
  obtain ⟨z, hz0, hz⟩ : ∃ L : ℝ, 0 ≤ L ∧ ∀ G : C(I → Spin N, ℝ),
      ‖lift (half S * G)‖ ≤ L * ‖lift G‖ := by
    refine ⟨‖half S‖, norm_nonneg _, fun G => ?_⟩
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    rw [mul_pow, norm_lift_sq, norm_lift_sq, ← integral_const_mul]
    refine integral_mono (((half S * G).continuous.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (((G.continuous.pow 2).integrable_of_hasCompactSupport
        (.of_compactSpace _)).const_mul _) fun σ => ?_
    dsimp only
    rw [ContinuousMap.mul_apply, mul_pow, ← sq_abs (half S σ)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      ((half S).norm_coe_le_norm σ) 2) (sq_nonneg _)
  have hg : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht : Tendsto (fun n : ℕ => z * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul z
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) ht
    have he : g n - f = -lift (half S * (evC F - flux hab S (ψ n))) := by
      rw [mul_sub, map_sub, neg_sub]
    rw [he, norm_neg]
    exact (hz _).trans (mul_le_mul_of_nonneg_left (hn n).le hz0)
  have hl (n : ℕ) : ⟪f, g n⟫_ℝ ≤ Real.sqrt K * ‖g n‖ := by
    rw [inner_half, ← Real.sqrt_sq (norm_nonneg (g n)), norm_half_sq]
    exact h _ (hψ n)
  have hi : ⟪f, f⟫_ℝ ≤ Real.sqrt K * ‖f‖ :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.inner hg) (hg.norm.const_mul _) hl
  rw [real_inner_self_eq_norm_sq] at hi
  have hf : ‖f‖ ≤ Real.sqrt K := by
    by_contra hn
    push Not at hn
    have hp := (Real.sqrt_nonneg K).trans_lt hn
    nlinarith only [hi, mul_lt_mul_of_pos_right hn hp]
  rw [← norm_half_sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans_eq (Real.sq_sqrt hK)

theorem le_sqrt_mul_sqrt {x p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : ∀ t > 0, 2 * x ≤ t * p + q / t) : x ≤ Real.sqrt p * Real.sqrt q := by
  rcases hp.eq_or_lt with hp0 | hp0
  · rw [← hp0, Real.sqrt_zero, zero_mul]
    by_contra hx
    push Not at hx
    have := h (q / x + 1) (by positivity)
    rw [← hp0, mul_zero, zero_add, le_div_iff₀ (by positivity)] at this
    have h2 : 2 * x * (q / x + 1) = 2 * q + 2 * x := by field_simp
    linarith only [this, h2, hx, hq]
  rcases hq.eq_or_lt with hq0 | hq0
  · rw [← hq0, Real.sqrt_zero, mul_zero]
    by_contra hx
    push Not at hx
    have := h (x / p) (by positivity)
    rw [← hq0, zero_div, add_zero, div_mul_cancel₀ _ hp0.ne'] at this
    linarith only [this, hx]
  have hsp := Real.sqrt_pos.mpr hp0
  have hsq := Real.sqrt_pos.mpr hq0
  have := h (Real.sqrt q / Real.sqrt p) (by positivity)
  have h1 : Real.sqrt q / Real.sqrt p * p = Real.sqrt p * Real.sqrt q := by
    rw [div_mul_eq_mul_div, div_eq_iff hsp.ne', mul_right_comm, Real.mul_self_sqrt hp, mul_comm]
  have h2 : q / (Real.sqrt q / Real.sqrt p) = Real.sqrt p * Real.sqrt q := by
    rw [div_div_eq_mul_div, div_eq_iff hsq.ne', mul_assoc, Real.mul_self_sqrt hq, mul_comm]
  rw [h1, h2] at this
  linarith only [this]

variable [DecidableEq I]

/-- The pairing of a visible polynomial with the conditional drift. -/
theorem mass_flux (hab : a ≠ b) (hF : F ∈ visible I a b)
    (ψ : Poly I N) : mass (act a u v J h B) (evC F * flux hab (act a u v J h B) ψ) =
      ∑ i, ∑ k ∈ outside a b,
        total (act a u v J h B) (X (i, a) * (pderiv (i, k) F * pderiv (i, k) ψ)) := by
  let S := act a u v J h B
  have h1 := integral_condition hab S (G := evC F) (visible_ev hab hF) (evC (drift a b S ψ))
  exact h1.trans (integral_drift S hF ψ)

/-- The pairing with the conditional magnetization. -/
theorem mass_flux_magnet (hab : a ≠ b) (hB : B ∈ visible I a b) (hF : F ∈ visible I a b)
    {ψ : Poly I N} (hψ : ψ ∈ visible I a b) :
    mass (act a u v J h B) (evC F * flux hab (act a u v J h B) ψ) =
      ∫ σ, (∑ i, magnet a b u v J h σ i * ∑ k ∈ outside a b, ev (pderiv (i, k) F) σ *
        ev (pderiv (i, k) ψ) σ) * Real.exp (ev (act a u v J h B) σ) ∂prior I N := by
  let S := act a u v J h B
  rw [mass_flux hab hF ψ]
  have h1 (i : I) (k : Fin N) := mass_condition hab S
    (mul_mem (visible_pderiv hF (i, k)) (visible_pderiv hψ (i, k))) (X (i, a))
  simp only [S] at h1
  simp only [← h1, ← mass_sum]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [ContinuousMap.sum_apply, ContinuousMap.mul_apply, evC_apply, ev_mul,
    condition_first hab hB, Finset.mul_sum]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
