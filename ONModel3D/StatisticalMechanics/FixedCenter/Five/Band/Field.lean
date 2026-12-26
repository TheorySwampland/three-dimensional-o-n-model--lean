module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Uniform

/-! Quadratic version of the chessboard estimate in `centerstep/band.md`.
The scale `τ` is fixed before sending the volume to infinity. Its reciprocal
susceptibility `τ ^ (2-r)` will regularize the zero and intermediate frequencies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band

open Filter MeasureTheory LeeYang PhaseDiagram

variable {N : ℕ+} {β : ℝ} {F : Spin N → ℝ} {k : ℕ}

/-- Subtract a separate pressure cost at each site before the reflection. -/
theorem field_of_uniform (hβ : 0 ≤ β) (hF : Continuous F) {q : ℝ → ℝ}
    (hq : ∀ s : ℝ, mean (Large.action β (dyadicProjection k))
      (fun σ => Real.exp (s * ∑ x, F (σ x))) ≤ Real.exp (q s * Fintype.card (DyadicTorus k)))
    (w : DyadicTorus k → ℝ) :
    (∫ σ, Real.exp (∑ x, w x * F (σ x)) ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
      Real.exp (∑ x, q (w x)) := by
  let W (x : DyadicTorus k) : C(Spin N, ℝ) :=
    ⟨fun z => w x * F z - q (w x), (hF.const_mul _).sub continuous_const⟩
  obtain ⟨i, hi⟩ := chessboard hβ W
  rw [Large.Angle.mean_action, Large.Angle.mean_action] at hi
  simp only [W, ContinuousMap.coe_mk, Finset.sum_sub_distrib, Real.exp_sub, integral_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hi
  have hb := hq (w i)
  rw [Large.Angle.mean_action, mul_comm (q (w i))] at hb
  exact (div_le_one (Real.exp_pos _)).mp (hi.trans ((div_le_one (Real.exp_pos _)).mpr hb))

theorem rpow_le_quadratic {τ : ℝ} (hτ : 0 < τ) (s : ℝ) :
    |s| ^ r ≤ τ ^ r + s ^ 2 / τ ^ (2 - r) := by
  have hr : 0 ≤ r := by norm_num [r]
  rcases le_total |s| τ with hs | hs
  · exact (Real.rpow_le_rpow (abs_nonneg _) hs hr).trans (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
  calc
    _ ≤ |s| ^ r * |s| ^ (2 - r) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hτ.le hs (by norm_num [r])) (by positivity)
    _ = s ^ 2 := by
      rw [← Real.rpow_add (hτ.trans_le hs), add_sub_cancel, Real.rpow_two, sq_abs]

/-- The chessboard estimate with a quadratic majorant, uniform in the entire field. -/
theorem quadratic_field (hβ : 0 ≤ β) (hF : Continuous F) {C : ℝ} (hC : 0 < C)
    (hp : Homogeneous β F C) :
    ∃ A : ℝ, 0 < A ∧ ∀ τ : ℝ, 0 < τ → ∀ᶠ k in atTop, ∀ w : DyadicTorus k → ℝ,
      (∫ σ, Real.exp (∑ x, w x * F (σ x)) ∂(torusLaw N β (dyadicProjection k)).toMeasure) ≤
        Real.exp (A * (τ ^ r * Fintype.card (DyadicTorus k) + (∑ x, w x ^ 2) / τ ^ (2 - r))) := by
  obtain ⟨D, hD, hd⟩ := uniform_field hF hC hp
  refine ⟨D+1, by positivity, fun τ hτ => ?_⟩
  filter_upwards [hd (τ ^ r) (by positivity)] with k hk w
  let q (s : ℝ) := (D+1) * (τ ^ r + s ^ 2 / τ ^ (2-r))
  have hq (s : ℝ) : D * |s| ^ r + τ ^ r ≤ q s := by
    rw [show q s = D * (τ ^ r + s ^ 2 / τ ^ (2-r)) + (τ ^ r + s ^ 2 / τ ^ (2-r))
      from by unfold q; ring]
    exact add_le_add (mul_le_mul_of_nonneg_left (rpow_le_quadratic hτ s) hD.le)
      (le_add_of_nonneg_right (by positivity))
  refine (field_of_uniform hβ hF (q := q) (fun s => (hk s).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hq s) (by positivity)))) w).trans_eq ?_
  simp only [q, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (τ ^ r)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Band
end
