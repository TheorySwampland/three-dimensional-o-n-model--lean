module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Limit

/-! # Square-root growth of the local absolute moments -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace

open MeasureTheory

open Critical Filter QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 1}
  {C ε M : ℝ} {x : Point 2} {f g : RealTest}

variable {s q : ℕ → ℕ}

private theorem power_exp_pair (x : ℝ) (k : ℕ) :
    |x|^k ≤ (k:ℝ)^k * (Real.exp x + Real.exp (-x)) := by
  have he : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos h]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hh := (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (abs_nonneg x) k)
  rw [mul_comm] at hh
  exact hh.trans (mul_le_mul (by exact_mod_cast Nat.factorial_le_pow k)
    he (Real.exp_pos _).le (by positivity))

private theorem power_bound {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {X : Ω → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (h : ∀ t : ℝ, Integrable (fun ω => Real.exp (t * X ω)) ρ ∧
      (∫ ω, Real.exp (t * X ω) ∂ρ) ≤ Real.exp (t^2 * V))
    {k : ℕ} (hk : 0 < k) :
    (∫ ω, |X ω|^k ∂ρ) ≤ 2 * (Real.exp 1 * Real.sqrt k * Real.sqrt V)^k := by
  have hlim : Tendsto (fun a : ℝ => 2 * (Real.exp 1 * Real.sqrt k * a)^k)
      (𝓝[>] (Real.sqrt V)) (𝓝 (2 * (Real.exp 1 * Real.sqrt k * Real.sqrt V)^k)) :=
    (show Continuous (fun a : ℝ => 2 * (Real.exp 1 * Real.sqrt k * a)^k) by
      fun_prop).continuousWithinAt
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : Real.sqrt V < a := ha
  have ha₀ := (Real.sqrt_nonneg _).trans_lt ha'
  let t := Real.sqrt k / a
  have ht : 0 < t := by unfold t; positivity
  have he : t^2 * V ≤ k := by
    have h₁ := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha'.le 2
    rw [Real.sq_sqrt hV] at h₁
    refine (mul_le_mul_of_nonneg_left h₁ (sq_nonneg t)).trans_eq ?_
    rw [← mul_pow, show t * a = Real.sqrt k from div_mul_cancel₀ _ ha₀.ne',
      Real.sq_sqrt (Nat.cast_nonneg _)]
  have hh (ω : Ω) : t^k * |X ω|^k ≤
      (k:ℝ)^k * (Real.exp (t * X ω) + Real.exp (-t * X ω)) := by
    simpa only [abs_mul, abs_of_pos ht, mul_pow, neg_mul] using power_exp_pair (t * X ω) k
  have hi := integral_mono_of_nonneg (ae_of_all ρ fun ω =>
    mul_nonneg (pow_nonneg ht.le k) (pow_nonneg (abs_nonneg (X ω)) k))
    (((h t).1.add (h (-t)).1).const_mul ((k:ℝ)^k)) (ae_of_all ρ hh)
  simp only [Pi.add_apply] at hi
  rw [integral_const_mul, integral_const_mul, integral_add (h t).1 (h (-t)).1] at hi
  have hprice := Real.exp_le_exp.mpr he
  have hsum := add_le_add ((h t).2.trans hprice)
    ((h (-t)).2.trans (by simpa only [neg_sq] using hprice))
  rw [← two_mul] at hsum
  apply le_of_mul_le_mul_left _ (pow_pos ht k)
  refine (hi.trans (mul_le_mul_of_nonneg_left hsum (by positivity))).trans_eq ?_
  have hscale : t * (Real.exp 1 * Real.sqrt k * a) = Real.exp 1 * k := by
    have he' : t * a = Real.sqrt k := div_mul_cancel₀ _ ha₀.ne'
    rw [show t * (Real.exp 1 * Real.sqrt k * a) =
      Real.exp 1 * (Real.sqrt k * (t*a)) by ring, he', ← sq, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [mul_left_comm (t^k), ← mul_pow, hscale, mul_pow, ← Real.exp_natCast_mul, mul_one]
  ring

/-- After taking the `k`-th root the order dependence is bounded by
a constant times `√k`, uniformly in the support center. -/
theorem absolute_moment (h : Law.Control ν C) (hs : ∀ n, 1 ≤ s n)
    (hq : Tendsto q atTop atTop) (hl : Law.Limit ν s q μ)
    (hf : TestBound f x ε M) {k : ℕ} (hk : 0 < k) :
    (∫ ω, |ω (componentTest 0 f)|^k ∂μ.toMeasure) ≤
      2 * (Real.exp 1 * Real.sqrt k * Real.sqrt (4 * rate C * (ε^5 * M^2)))^k := by
  have hε := hf.pos
  have hr := rate_nonneg C
  refine power_bound (by positivity) (fun t => ?_) hk
  have hu := reading_exp_limit h hs hq hf (hl.weak _) t
  refine ⟨hu.1, hu.2.trans_eq ?_⟩
  congr 1
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Laplace
end
