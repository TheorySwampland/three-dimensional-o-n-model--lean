module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Schedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Replacing the projected true response at positive distance

The error after subtracting the leading coefficient at each length
combines with the quantitative bound for that coefficient. This yields
(7) of `xy-stress/unit.md` on the original lattice at every fixed ratio.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Filter Real
open scoped Topology

/-- Rounding a positive macroscopic ratio changes the cubic bound by
at most a constant depending on that ratio. -/
theorem floor_prediction_bound {U : Observable} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 3 * prediction U k ≤ K) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 * prediction U ⌊ρ * n⌋₊ ≤ K := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨(2 / ρ) ^ 3 * C, by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => ρ * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hρ
  filter_upwards [(tendsto_nat_floor_atTop.comp ht).eventually hc, ht.eventually_ge_atTop 1]
    with n hn hn'
  have hratio : (n : ℝ) ≤ 2 / ρ * (⌊ρ * n⌋₊ : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
    linarith only [Nat.div_two_lt_floor hn']
  calc
    _ ≤ (2 / ρ * (⌊ρ * n⌋₊ : ℝ)) ^ 3 * prediction U ⌊ρ * n⌋₊ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hratio 3)
        (prediction_nonneg _ _)
    _ ≤ _ := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hn (by positivity)

/-- The cost of substituting a different coefficient of the same
bounded reference observable. -/
theorem prediction_substitution {X U : Observable} (hX : Measurable X)
    (hU : IsBoundedObservable U) (c t : ℝ) (r : ℕ) :
    |prediction (X - t • U) r - prediction (X - c • U) r| ≤
      |c - t| * prediction U r := by
  have hh := abs_prediction_add_sub_le (hX.sub (hU.1.const_smul c)) (hU.smul (c - t)) r
  rw [sub_smul, sub_add_sub_cancel, ← sub_smul, prediction_smul] at hh
  exact hh

/-- Restore the sign and cell scale. The sign is positive in
`T n + ((n : ℝ) ^ 3 / l) • U` because the response template carries a minus sign. -/
theorem prediction_true_response {T : ℕ → Observable} {U : Observable}
    {n : ℕ} (hn : 0 < n) (hT : Measurable (T n)) (hU : IsBoundedObservable U)
    (c l : ℝ) (r : ℕ) :
    prediction (T n + ((n : ℝ) ^ 3 / l) • U) r ≤
      (n : ℝ) ^ 3 * prediction (responseTemplate T n - c • U) r +
      |c - l⁻¹| * ((n : ℝ) ^ 3 * prediction U r) := by
  have he : T n + ((n : ℝ) ^ 3 / l) • U =
      (-(n : ℝ) ^ 3) • (responseTemplate T n - l⁻¹ • U) := by
    rw [smul_sub, responseTemplate_scale T hn, smul_smul, neg_mul, neg_smul,
      sub_neg_eq_add, div_eq_mul_inv]
  have hX : Measurable (responseTemplate T n) := hT.const_smul _
  have hb := (abs_le.mp (prediction_substitution hX hU c l⁻¹ r)).2
  rw [he, prediction_smul, abs_neg, abs_of_nonneg (by positivity), mul_left_comm |c - l⁻¹|,
    ← mul_add]
  exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hb) (by positivity)

/-- The true fixed-distance prediction has a quantitative remainder
even when the measured factor only converges qualitatively. -/
theorem prediction_replacement_rate {h c : ℕ → ℝ} {a b δ η l ρ : ℝ}
    {T : ℕ → Observable} {U : Observable} (hh : ReportScaleBound h a δ)
    (hη : 0 < η) (hρ : 0 < ρ)
    (hT : ∀ᶠ n in atTop, Measurable (T n)) (hU : IsBoundedObservable U)
    (href : ∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 3 * prediction U k ≤ K)
    (hc : ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, |c n - l⁻¹| ≤ D * stretchedError b δ n)
    (hlocal : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 3 *
      prediction (responseTemplate T n - c n • U) ⌊ρ * n⌋₊ ≤ C * h n ^ η) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop, prediction (T n + ((n : ℝ) ^ 3 / l) • U) ⌊ρ * n⌋₊ ≤
      E * stretchedError (min (a * η) b) δ n := by
  obtain ⟨K, hK, hk⟩ := floor_prediction_bound hρ href
  obtain ⟨D, hD, hd⟩ := hc
  obtain ⟨C, hC, hq⟩ := hlocal
  refine ⟨C + D * K, by positivity, ?_⟩
  filter_upwards [hk, hd, hq, hT, hh.power_bound hη, eventually_gt_atTop 0]
    with n hn₁ hn₂ hn₃ hn₄ hn₅ hn
  apply (prediction_true_response hn hn₄ hU (c n) l _).trans
  rw [add_mul, mul_right_comm D]
  apply add_le_add
  · exact hn₃.trans (mul_le_mul_of_nonneg_left
      (hn₅.trans (stretchedError_antitone (min_le_left _ _) hn)) hC.le)
  · apply mul_le_mul _ hn₁ (mul_nonneg (by positivity) (prediction_nonneg _ _))
      (mul_nonneg hD.le (stretchedError_pos ..).le)
    exact hn₂.trans (mul_le_mul_of_nonneg_left
      (stretchedError_antitone (min_le_right _ _) hn) hD.le)

/-- The true-lattice prediction estimates and the two-window Ward
normalization give a positive limiting factor and the estimate (7)
for every fixed macroscopic ratio. The exponent in (7) is independent
of the ratio. -/
theorem HasDualBound.limit_and_replacement {P : Observable → Prop}
    {L : Observable → ℝ} {w h : ℕ → ℝ} {a δ ε η : ℝ} {T : ℕ → Observable}
    {U : Observable} (hd : HasDualBound P L w) (hw : ∀ n, 0 < w n) (hslow : Slow w)
    (hh : ReportScaleBound h a δ) (hε : 0 < ε) (hη : 0 < η)
    (hP : ∀ᶠ n in atTop, P (responseTemplate T n))
    (hs : ∀ᶠ n in atTop, DependsOn (T n) (box n : Set Site))
    (hT : ∀ᶠ n in atTop, Measurable (T n)) (hU : IsBoundedObservable U)
    (hstep : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2 * n →
      prediction (T m - ((m : ℝ) / n) ^ 3 • T n) m ≤ C * h n ^ ε)
    (hward : Tendsto (fun n => L (responseTemplate T n) * w n) atTop (𝓝 1))
    (href : ∃ K : ℝ, 0 < K ∧ ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ 3 * prediction U k ≤ K)
    (hlocal : ∀ ρ : ℝ, 0 < ρ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ 3 * prediction (responseTemplate T n - L (responseTemplate T n) • U)
        ⌊ρ * n⌋₊ ≤ C * h n ^ η) :
    ∃ l : ℝ, 0 < l ∧ Tendsto w atTop (𝓝 l) ∧
      Tendsto (fun n => L (responseTemplate T n)) atTop (𝓝 l⁻¹) ∧
      ∃ b : ℝ, 0 < b ∧ ∀ ρ : ℝ, 0 < ρ → ∃ E : ℝ, 0 < E ∧ ∀ᶠ n : ℕ in atTop,
        prediction (T n + ((n : ℝ) ^ 3 / l) • U) ⌊ρ * n⌋₊ ≤ E * stretchedError b δ n := by
  obtain ⟨B, hB, hb⟩ := hd.adjacent (e := fun n => h n ^ ε) hw hslow hP hs hstep
  obtain ⟨l, hl, hw', hc', hr⟩ := hh.exists_factor_limit hε hw hward hB hb
  refine ⟨l, hl, hw', hc', min (a * η) (a * ε / 2), ?_, fun ρ hρ => ?_⟩
  · have := hh.amplitude
    positivity
  exact prediction_replacement_rate hh hη hρ hT hU href hr (hlocal ρ hρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
