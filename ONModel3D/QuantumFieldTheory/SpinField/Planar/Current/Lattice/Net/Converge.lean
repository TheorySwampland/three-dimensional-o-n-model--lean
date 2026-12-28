module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Combine

/-!
# Convergence of unbounded magnetic readings

A continuous reading with all moments bounded along the lattice has a
convergent mean. Such readings are closed under sums and products and
contain the field on compact tests and its exponentials.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Current.Lattice.Layer (exponential_uniform)
open Current.Lattice.Identify (sampled law_integral law_integrable)
open StatisticalMechanics.Stiffness.Orbit (tendsto_integral_of_sq integral_sq_le_of_tendsto)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a : ℕ → Spacing}
    {Φ Ψ : Field 2 → ℝ}

/-- A continuous reading with all moments bounded along the lattice. -/
structure Tame (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (a : ℕ → Spacing) (Φ : Field 2 → ℝ) : Prop where
  continuous : Continuous Φ
  moment : ∀ p : ℕ, ∃ B : ℝ, ∀ᶠ k in atTop, (∫ σ, |Φ (sampled z S (a k) σ)| ^ p ∂ν.toMeasure) ≤ B

theorem sampled_field (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing) :
    Continuous (sampled z S b) := (lattice_scaled hS z).continuous b

theorem reading_integrable (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (hΦ : Continuous Φ) : Integrable (fun σ => Φ (sampled z S b σ)) ν.toMeasure :=
  (hΦ.comp (sampled_field hS z b)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem Tame.add (hS : IsRawField S) (h : Tame ν S z a Φ) (h' : Tame ν S z a Ψ) :
    Tame ν S z a fun ω => Φ ω + Ψ ω := by
  refine ⟨h.continuous.add h'.continuous, fun p => ?_⟩
  obtain ⟨B, hB⟩ := h.moment p
  obtain ⟨B', hB'⟩ := h'.moment p
  refine ⟨2 ^ p * (B + B'), ?_⟩
  filter_upwards [hB, hB'] with k h₁ h₂
  have hp (x y : ℝ) : |x + y| ^ p ≤ 2 ^ p * (|x| ^ p + |y| ^ p) := by
    have h₀ : |x + y| ≤ 2 * max |x| |y| := by
      have := abs_add_le x y
      linarith [le_max_left |x| |y|, le_max_right |x| |y|]
    refine (pow_le_pow_left₀ (abs_nonneg _) h₀ p).trans ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rcases le_total |x| |y| with hx | hx
    · rw [max_eq_right hx]
      exact le_add_of_nonneg_left (by positivity)
    · rw [max_eq_left hx]
      exact le_add_of_nonneg_right (by positivity)
  have i₁ := reading_integrable (ν := ν) hS z (a k) (h.continuous.abs.pow p)
  have i₂ := reading_integrable (ν := ν) hS z (a k) (h'.continuous.abs.pow p)
  refine (integral_mono (reading_integrable hS z (a k) ((h.continuous.add h'.continuous).abs.pow p))
    ((i₁.fun_add i₂).const_mul (2 ^ p)) fun σ => hp _ _).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((integral_add i₁ i₂).trans_le (add_le_add h₁ h₂)) (by positivity)

theorem Tame.mul (hS : IsRawField S) (h : Tame ν S z a Φ) (h' : Tame ν S z a Ψ) :
    Tame ν S z a fun ω => Φ ω * Ψ ω := by
  refine ⟨h.continuous.mul h'.continuous, fun p => ?_⟩
  obtain ⟨B, hB⟩ := h.moment (p * 2)
  obtain ⟨B', hB'⟩ := h'.moment (p * 2)
  refine ⟨B + B', ?_⟩
  filter_upwards [hB, hB'] with k h₁ h₂
  have hp (x y : ℝ) : |x * y| ^ p ≤ |x| ^ (p * 2) + |y| ^ (p * 2) := by
    rw [abs_mul, mul_pow, pow_mul, pow_mul]
    nlinarith [sq_nonneg (|x| ^ p - |y| ^ p), sq_nonneg (|x| ^ p), sq_nonneg (|y| ^ p)]
  have i₁ := reading_integrable (ν := ν) hS z (a k) (h.continuous.abs.pow (p * 2))
  have i₂ := reading_integrable (ν := ν) hS z (a k) (h'.continuous.abs.pow (p * 2))
  exact ((integral_mono (reading_integrable hS z (a k)
    ((h.continuous.mul h'.continuous).abs.pow p)) (i₁.fun_add i₂) fun σ => hp _ _).trans_eq
      (integral_add i₁ i₂)).trans (add_le_add h₁ h₂)

theorem tame_bounded (hS : IsRawField S) (hΦ : Continuous Φ) {B : ℝ} (hB : ∀ ω, |Φ ω| ≤ B) :
    Tame ν S z a Φ := by
  refine ⟨hΦ, fun p => ⟨B ^ p, .of_forall fun k => ?_⟩⟩
  refine (integral_mono (reading_integrable hS z (a k) (hΦ.abs.pow p)) (integrable_const (B ^ p))
    fun σ => pow_le_pow_left₀ (abs_nonneg _) (hB _) p).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

theorem tame_const (hS : IsRawField S) (c : ℝ) : Tame ν S z a fun _ => c :=
  tame_bounded hS continuous_const fun _ => le_rfl

theorem tame_exp (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) {f : SpinTest 2}
    (hf : HasCompactSupport ⇑f) : Tame ν S z a fun ω => Real.exp (ω f) := by
  have hc : Continuous fun ω : Field 2 => ω f := continuous_eval_const f
  refine ⟨Real.continuous_exp.comp hc, fun p => ?_⟩
  obtain ⟨C, hC, hb⟩ := exponential_uniform hν hS h f hf (p := p + 1) (by positivity)
  refine ⟨C, ?_⟩
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually hb] with k hk
  refine (integral_mono (reading_integrable hS z (a k) ((Real.continuous_exp.comp hc).abs.pow p))
    hk.1 fun σ => ?_).trans hk.2
  change |Real.exp ((z (a k)).val * S (a k) σ f)| ^ p ≤ _
  rw [abs_of_pos (Real.exp_pos _), ← Real.exp_natCast_mul]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem tame_field (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : Vanishing a) {f : SpinTest 2}
    (hf : HasCompactSupport ⇑f) : Tame ν S z a fun ω => ω f := by
  have hc : Continuous fun ω : Field 2 => ω f := continuous_eval_const f
  refine ⟨hc, fun p => ?_⟩
  obtain ⟨C, hC, hb⟩ := exponential_uniform hν hS h f hf (p := 1) one_pos
  refine ⟨p.factorial * C, ?_⟩
  filter_upwards [(Ratio.tendsto_atBot_of_vanishing ha).eventually hb] with k hk
  refine (integral_mono (reading_integrable hS z (a k) (hc.abs.pow p))
    (hk.1.const_mul (p.factorial : ℝ)) fun σ => ?_).trans ?_
  · change |(z (a k)).val * S (a k) σ f| ^ p ≤ _
    have h₁ := Real.pow_div_factorial_le_exp _ (abs_nonneg ((z (a k)).val * S (a k) σ f)) p
    rw [div_le_iff₀ (by positivity)] at h₁
    rw [one_mul]
    exact h₁.trans_eq (mul_comm _ _)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hk.2 (Nat.cast_nonneg _)

/-- The means converge and the limit has finite second moment. -/
theorem Tame.limit (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (ha : Vanishing a) (hΦ : Tame ν S z a Φ) :
    Integrable (fun ω => Φ ω ^ 2) μ.toMeasure ∧
      Tendsto (fun k => ∫ σ, Φ (sampled z S (a k) σ) ∂ν.toMeasure) atTop
        (𝓝 (∫ ω, Φ ω ∂μ.toMeasure)) := by
  obtain ⟨B, hB⟩ := hΦ.moment 2
  obtain ⟨n, hn⟩ := eventually_atTop.mp hB
  have hl : Tendsto (fun k => law ν S z (a (k + n))) atTop (𝓝 μ) :=
    h.convergence.1.comp ((Ratio.tendsto_atBot_of_vanishing ha).comp (tendsto_add_atTop_nat n))
  have hc := hΦ.continuous
  have hi (k : ℕ) : Integrable (fun ω => Φ ω ^ 2) (law ν S z (a (k + n))).toMeasure :=
    law_integrable hS z _ (hc.pow 2).measurable (reading_integrable hS z _ (hc.pow 2))
  have hb (k : ℕ) : (∫ ω, Φ ω ^ 2 ∂(law ν S z (a (k + n))).toMeasure) ≤ B := by
    refine (law_integral hS z _ (f := fun ω => Φ ω ^ 2) (hc.pow 2).measurable).trans_le ?_
    have h₁ := hn (k + n) (Nat.le_add_left n k)
    simpa only [sq_abs] using h₁
  refine ⟨(integral_sq_le_of_tendsto hl hc hi hb).1, ?_⟩
  have ht := tendsto_integral_of_sq hl hc hi hb
  simp only [law_integral hS z _ hc.measurable] at ht
  exact (tendsto_add_atTop_iff_nat n).mp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Net
end
