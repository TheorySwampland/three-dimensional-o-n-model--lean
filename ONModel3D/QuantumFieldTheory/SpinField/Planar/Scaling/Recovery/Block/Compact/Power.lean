module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Kernel

/-! # Passing the three-halves moment through one conditional average -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [IsProbabilityMeasure μ]
    {P Q : Ω × Ω → ℝ}

theorem power_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x^(3/2:ℝ) = x * Real.sqrt x := by
  rw [show (3/2:ℝ) = 1/2 + 1 by norm_num,Real.rpow_add_of_nonneg hx (by norm_num) zero_le_one,
    Real.rpow_one,← Real.sqrt_eq_rpow,mul_comm]

theorem tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3 * Real.sqrt x * y ≤ x^(3/2:ℝ) + 2 * y^(3/2:ℝ) := by
  rw [power_sqrt hx,power_sqrt hy]
  have h := mul_nonneg (sq_nonneg (Real.sqrt x - Real.sqrt y))
    (add_nonneg (Real.sqrt_nonneg x) (mul_nonneg zero_le_two (Real.sqrt_nonneg y)))
  rw [← Real.sq_sqrt hx,← Real.sq_sqrt hy,Real.sqrt_sq (Real.sqrt_nonneg _),
    Real.sqrt_sq (Real.sqrt_nonneg _)]
  linarith only [h]

omit m [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
theorem continuous_power (hp : Continuous P) :
    Continuous (fun q => P q ^ (3/2:ℝ)) :=
  hp.rpow_const fun _ => Or.inr (by norm_num)

omit [T2Space Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
theorem mixture_le (hp : Channel μ P C) (hq : Channel μ Q C)
    [IsFiniteMeasure μ] (q : Ω × Ω) :
    mixture μ P Q q ^ (3/2:ℝ) ≤ mixture μ (fun w => P w ^ (3/2:ℝ)) Q q := by
  let x := mixture μ P Q q
  have hx : 0 ≤ x := mixture_nonneg hp hq q
  have hc : Continuous (fun h => Q (q.2,h)) := hq.continuous.comp (continuous_const.prodMk continuous_id)
  have ht : Continuous (fun h => P (q.1,h)) := hp.continuous.comp (continuous_const.prodMk continuous_id)
  have hi := compact_integrable (μ := μ) hc
  have hj := compact_integrable (μ := μ) (ht.mul hc)
  have hh := compact_integrable (μ := μ) ((ht.rpow_const
    (p := (3/2:ℝ)) (fun _ => Or.inr (by norm_num))).mul hc)
  have hb (h) : 3 * Real.sqrt x * (P (q.1,h) * Q (q.2,h)) ≤
      x^(3/2:ℝ) * Q (q.2,h) + 2 * (P (q.1,h)^(3/2:ℝ) * Q (q.2,h)) := by
    rw [← mul_assoc,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (tangent hx (hp.nonneg _)) (hq.nonneg _)
  have hu := integral_mono (hj.const_mul (3*Real.sqrt x))
    ((hi.const_mul _).add (hh.const_mul _)) hb
  rw [integral_const_mul,integral_add' (hi.const_mul _) (hh.const_mul _),integral_const_mul,
    integral_const_mul,hq.row,mul_one,power_sqrt hx] at hu
  rw [power_sqrt hx]
  change 3 * Real.sqrt x * x ≤ x * Real.sqrt x + 2 * mixture μ (fun w => P w ^ (3/2:ℝ)) Q q at hu
  linarith only [hu]

theorem mixture_moment (hp : Channel μ P C) (hq : Channel μ Q C) :
    Moment μ (mixture μ P Q) C := by
  have h₁ := compact_integrable (μ := μ.prod μ)
    (continuous_power (continuous_mixture (μ := μ) hp.continuous hq.continuous))
  have h₂ := compact_integrable (μ := μ.prod μ)
    (continuous_mixture (μ := μ) (continuous_power hp.continuous) hq.continuous)
  refine ⟨h₁, (integral_mono h₁ h₂ (mixture_le hp hq)).trans ?_⟩
  rw [integrate_left (continuous_power hp.continuous) hq]
  exact hp.moment.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
