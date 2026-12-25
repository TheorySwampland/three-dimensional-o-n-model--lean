module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Layer.Posterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Error

/-! Exponential moments of centred readings, and of the posterior means outside a small set of
records. See non-gaussianity/positive/coarse.md, the exponential moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} [MeasurableSpace Ω] {F G : Ω → ℝ} {β s : ℝ}

theorem tame_exp_abs (hF : Tame F) (β : ℝ) : Tame fun ω => Real.exp (|F ω| / β) := by
  obtain ⟨hF, B, hB⟩ := hF
  refine ⟨(hF.abs.div_const β).exp, Real.exp (B * |β⁻¹|), fun ω => ?_⟩
  rw [Real.abs_exp, div_eq_mul_inv]
  exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self β⁻¹) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (hB ω) (abs_nonneg _)))

theorem exp_mean_le {ρ : Measure Ω} [IsProbabilityMeasure ρ] (hF : Integrable F ρ)
    (h : Integrable (fun ω => Real.exp (F ω)) ρ) :
    Real.exp (∫ ω, F ω ∂ρ) ≤ ∫ ω, Real.exp (F ω) ∂ρ := by
  set c := ∫ ω, F ω ∂ρ with hc
  have h1 := integral_mono (μ := ρ) (f := fun ω => Real.exp c * (F ω - c + 1))
    (((hF.sub (integrable_const c)).add (integrable_const 1)).const_mul _) h fun ω => by
      have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (F ω - c)) (Real.exp_pos c).le
      rwa [← Real.exp_add, add_sub_cancel] at h2
  refine le_trans (le_of_eq ?_) h1
  rw [integral_const_mul, integral_add (f := fun ω => F ω - c) (hF.sub (integrable_const c))
    (integrable_const 1), integral_sub hF (integrable_const c)]
  simp [hc]

/-- Centring costs a factor two in the scale. -/
theorem centre_exp_le {ρ : Measure Ω} [IsProbabilityMeasure ρ] (hF : Tame F) (hβ : 0 < β) :
    ∫ ω, Real.exp (|F ω - ∫ ω', F ω' ∂ρ| / (2 * β)) ∂ρ ≤ ∫ ω, Real.exp (|F ω| / β) ∂ρ := by
  set m := ∫ ω', F ω' ∂ρ with hm
  have t1 := tame_exp_abs hF (2 * β)
  have ta : Tame fun ω => |F ω| := ⟨hF.1.abs, hF.2.imp fun B hB ω => by simpa using hB ω⟩
  have h1 : Real.exp (|m| / (2 * β)) ≤ ∫ ω, Real.exp (|F ω| / (2 * β)) ∂ρ := by
    have h2 := exp_mean_le (ρ := ρ) (F := fun ω => |F ω| / (2 * β)) (ta.integrable.div_const _)
      t1.integrable
    refine le_trans (Real.exp_le_exp.mpr ?_) h2
    rw [integral_div]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs (by positivity)
  have h3 : ∫ ω, Real.exp (|F ω - m| / (2 * β)) ∂ρ ≤
      (∫ ω, Real.exp (|F ω| / (2 * β)) ∂ρ) * Real.exp (|m| / (2 * β)) := by
    rw [← integral_mul_const]
    refine integral_mono (tame_exp_abs (tame_sub_const hF m) _).integrable
      (t1.integrable.mul_const _) fun ω => ?_
    simp only
    rw [← Real.exp_add, ← add_div]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_sub _ _) (by positivity))
  have h4 := weighted_sq (ρ := ρ) (tame_const 1) (fun _ => zero_le_one) t1
  have h5 (ω : Ω) : Real.exp (|F ω| / (2 * β)) ^ 2 = Real.exp (|F ω| / β) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  simp only [one_mul, h5] at h4
  have h6 : ∫ _ω : Ω, (1:ℝ) ∂ρ = 1 := by simp
  rw [h6, one_mul] at h4
  refine h3.trans ((mul_le_mul_of_nonneg_left h1 ?_).trans ?_)
  · exact integral_nonneg fun ω => (Real.exp_pos _).le
  · rwa [← sq]

variable {K k : ℕ} {P : Protocol V K} {q : V → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]

open scoped Classical in
/-- The Markov inequality for a posterior mean. -/
theorem markov_cond (hq : Regular q μ) (hG : Integrable G μ) (h0 : ∀ ω, 0 ≤ G ω) (hs : 0 < s)
    (k : ℕ) : (P.mean q μ fun ξ => if s < P.cond q μ k (fun _ => G) ξ then 1 else 0) ≤
      s⁻¹ * ∫ ω, G ω ∂μ := by
  let ξ₀ : Record K := fun _ => true
  rw [Protocol.mean, P.total_eq hq _ ξ₀]
  have h1 : ∫ ω, G ω ∂μ = P.cond q μ 0 (fun ξ _ => P.cond q μ k (fun _ => G) ξ) ξ₀ := by
    rw [P.cond_cond hq (Nat.zero_le k), P.cond_posterior hq hG]
    simp [Protocol.mass_zero, Protocol.like_zero]
  rw [h1, ← P.cond_smul]
  refine P.cond_mono hq (fun _ => integrable_const _) (fun _ => integrable_const _) fun ξ _ => ?_
  have h2 : 0 ≤ P.cond q μ k (fun _ => G) ξ := P.cond_nonneg hq fun _ ω => h0 ω
  split_ifs with h3
  · rw [← div_eq_inv_mul, le_div_iff₀ hs, one_mul]
    exact h3.le
  · positivity

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
