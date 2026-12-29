module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Positive

/-! The common modulus for absolutely continuous noise converts a
weighted quadratic signal bound into a uniform error for all tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal

open Filter MeasureTheory Stress.Fixed
open Stress.Fixed.Gap.Report
  (Test smooth smooth_test continuous_smooth momentWeight momentWeight_integrable)
open Recovery.Prediction (cost modulus)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

private theorem smooth_quadratic {noise : ProbabilityMeasure ℝ}
    (hn : noise.toMeasure ≪ volume) (m : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : (Fin m → ℝ) → ℝ), Test w 1 → ∀ v u,
      |smooth noise w v - smooth noise w u| ≤ e + K * ‖v - u‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := modulus hn m (half_pos he)
  let A := B * (m : ℝ)
  let δ := (e / 2) / (A + 1)
  have hA : 0 ≤ A := mul_nonneg hB.le (Nat.cast_nonneg _)
  have hden : 0 < A + 1 := by linarith only [hA]
  have hδ : 0 < δ := div_pos (half_pos he) hden
  let K := 2 / δ ^ 2
  have hK : 0 ≤ K := div_nonneg (by norm_num) (sq_nonneg _)
  refine ⟨K, hK, fun w hw v u => ?_⟩
  have hsum : (∑ i, cost (v i) (u i)) ≤ (m : ℝ) * ‖v - u‖ := by
    calc
      _ ≤ ∑ _ : Fin m, ‖v - u‖ := by
        refine Finset.sum_le_sum fun i _ => (min_le_right _ _).trans ?_
        simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - u) i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : ‖v - u‖ ≤ δ
  · have hprod : δ * (A + 1) = e / 2 := div_mul_cancel₀ _ hden.ne'
    have hfirst := (hb w hw v u).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hB.le))
    rw [← mul_assoc] at hfirst
    have hnear := (mul_le_mul_of_nonneg_left h hA)
    have hsmall : e / 2 + A * ‖v - u‖ ≤ e := by nlinarith only [hprod, hnear, hδ]
    exact (hfirst.trans hsmall).trans (le_add_of_nonneg_right (mul_nonneg hK (sq_nonneg _)))
  · have hlarge : δ ≤ ‖v - u‖ := (lt_of_not_ge h).le
    have htwo : (2 : ℝ) ≤ K * ‖v - u‖ ^ 2 := by
      refine (div_mul_cancel₀ 2 (pow_ne_zero 2 hδ.ne')).symm.le.trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hlarge 2) hK
    calc
      _ ≤ |smooth noise w v| + |smooth noise w u| := abs_sub _ _
      _ ≤ 2 :=
        (add_le_add ((smooth_test noise hw).2 v) ((smooth_test noise hw).2 u)).trans_eq (by norm_num)
      _ ≤ _ := htwo.trans (le_add_of_nonneg_left he.le)

/-- A uniform squared moment for an increasingly magnified discrepancy
makes the weighted smoothing error small, uniformly in the test. -/
theorem weighted_small {ν : ProbabilityMeasure Ω} {noise : ProbabilityMeasure ℝ} {m : ℕ}
    (hn : noise.toMeasure ≪ volume) {P : ℕ → Observable}
    (hP : ∀ i, IsBoundedObservable (P i))
    {Y Z : ℕ → Ω → (Fin m → ℝ)} (hY : ∀ i, Continuous (Y i)) (hZ : ∀ i, Continuous (Z i))
    {τ : ℕ → ℕ} (hτ : Tendsto τ atTop atTop)
    {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᶠ i in atTop,
      (∫ σ, |P i σ| * (1 + ‖(τ i : ℝ) • (Y i σ - Z i σ)‖ ^ 2) ∂ν.toMeasure) ≤ C)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ i in atTop, ∀ w : (Fin m → ℝ) → ℝ, Test w 1 →
      (∫ σ, |P i σ| * |smooth noise w (Y i σ) - smooth noise w (Z i σ)| ∂ν.toMeasure) ≤ e := by
  let δ := e / (C + 1)
  have hC' : 0 < C + 1 := by linarith only [hC]
  have hδ : 0 < δ := div_pos he hC'
  obtain ⟨K, hK, hh⟩ := smooth_quadratic hn m hδ
  have ht : Tendsto (fun i => (τ i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hτ
  filter_upwards [hbound, ht.eventually_ge_atTop (max 1 (K / δ))] with i hi hs w hw
  have hτ' : 1 ≤ (τ i : ℝ) := (le_max_left _ _).trans hs
  have hτ0 : 0 ≤ (τ i : ℝ) := zero_le_one.trans hτ'
  have hτ2 : (τ i : ℝ) ≤ (τ i : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg hτ0 (sub_nonneg.mpr hτ')]
  have hKD : K ≤ δ * (τ i : ℝ) ^ 2 := by
    have h := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hs)
    exact (h.trans_eq (mul_comm _ _)).trans (mul_le_mul_of_nonneg_left hτ2 hδ.le)
  let E (σ : Ω) := smooth noise w (Y i σ) - smooth noise w (Z i σ)
  let F (σ : Ω) := (τ i : ℝ) • (Y i σ - Z i σ)
  have hF : Continuous F := ((hY i).sub (hZ i)).const_smul (τ i : ℝ)
  have hE : IsBoundedObservable E := .of_continuous
    (((continuous_smooth hn hw).comp (hY i)).sub ((continuous_smooth hn hw).comp (hZ i)))
  have hleft : Integrable (fun σ => |P i σ| * |E σ|) ν.toMeasure :=
    by simpa only [abs_mul] using (((hP i).mul hE).integrable ν).abs
  have hright := (momentWeight_integrable ν (hP i) hF).const_mul δ
  have hpoint (σ : Ω) : |E σ| ≤ δ * momentWeight F σ := by
    refine (hh w hw (Y i σ) (Z i σ)).trans ?_
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hKD (sq_nonneg _))).trans_eq ?_
    simp only [momentWeight, F, norm_smul, Real.norm_of_nonneg hτ0]
    ring
  change (∫ σ, |P i σ| * |E σ| ∂ν.toMeasure) ≤ e
  calc
    _ ≤ ∫ σ, δ * (|P i σ| * momentWeight F σ) ∂ν.toMeasure :=
      integral_mono hleft hright fun σ =>
        (mul_le_mul_of_nonneg_left (hpoint σ) (abs_nonneg _)).trans_eq (mul_left_comm _ _ _)
    _ ≤ δ * C := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hi hδ.le
    _ ≤ e := ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ.le)).trans_eq
      (div_mul_cancel₀ _ hC'.ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Signal
