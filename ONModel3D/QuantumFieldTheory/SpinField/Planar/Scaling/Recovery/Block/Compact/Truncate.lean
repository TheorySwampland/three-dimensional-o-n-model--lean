module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Power

/-! # Truncation in the two visible variables -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [SecondCountableTopology Ω] [IsProbabilityMeasure μ]
    {P Q : Ω × Ω → ℝ}

variable {T : ℝ}

def trim (T : ℝ) (P : Ω × Ω → ℝ) (q : Ω × Ω) := min (P q) (T^2)

omit m [BorelSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω] in
theorem continuous_trim (T : ℝ) (hp : Continuous P) : Continuous (trim T P) :=
  hp.min continuous_const

theorem truncate_one (T : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    T * (x - min x (T^2)) ≤ x^(3/2:ℝ) := by
  rw [power_sqrt hx,mul_comm x]
  rcases le_total x (T^2) with h|h
  · rw [min_eq_left h,sub_self,mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hx
  rw [min_eq_right h]
  exact (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le h)
    (sub_nonneg.mpr h)).trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (sq_nonneg _)) (Real.sqrt_nonneg _))

theorem truncate_pair (T : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    T * (x*y - min x (T^2) * min y (T^2)) ≤
      x^(3/2:ℝ)*y + x*y^(3/2:ℝ) := by
  have h₁ := mul_le_mul_of_nonneg_right (truncate_one T hx) hy
  have h₂ := mul_le_mul_of_nonneg_left (truncate_one T hy) (le_min hx (sq_nonneg T))
  have h₃ := mul_le_mul_of_nonneg_right (min_le_left x (T^2)) (Real.rpow_nonneg hy (3/2:ℝ))
  linarith only [h₁,h₂,h₃]

omit [T2Space Ω] [SecondCountableTopology Ω] [IsProbabilityMeasure μ] in
theorem pair_error (hp : Channel μ P C) (hq : Channel μ Q C) [IsFiniteMeasure μ]
    (T : ℝ) (q : Ω × Ω) :
    T * |mixture μ P Q q - mixture μ (trim T P) (trim T Q) q| ≤
      mixture μ (fun w => P w ^ (3/2:ℝ)) Q q + mixture μ P (fun w => Q w ^ (3/2:ℝ)) q := by
  have hc {X Y : Ω × Ω → ℝ} (hx : Continuous X) (hy : Continuous Y) :
      Integrable (fun h => X (q.1,h) * Y (q.2,h)) μ :=
    compact_integrable ((hx.comp (continuous_const.prodMk continuous_id)).mul
      (hy.comp (continuous_const.prodMk continuous_id)))
  have h₁ := hc hp.continuous hq.continuous
  have h₂ := hc (continuous_trim T hp.continuous) (continuous_trim T hq.continuous)
  have h₃ := hc (continuous_power hp.continuous) hq.continuous
  have h₄ := hc hp.continuous (continuous_power hq.continuous)
  have hm : mixture μ (trim T P) (trim T Q) q ≤ mixture μ P Q q :=
    integral_mono h₂ h₁ fun h => mul_le_mul (min_le_left _ _) (min_le_left _ _)
      (le_min (hq.nonneg _) (sq_nonneg _)) (hp.nonneg _)
  rw [abs_of_nonneg (sub_nonneg.mpr hm)]
  unfold mixture
  rw [← integral_sub h₁ h₂,← integral_const_mul,← integral_add h₃ h₄]
  exact integral_mono ((h₁.sub h₂).const_mul _) (h₃.add h₄) fun _ =>
    truncate_pair _ (hp.nonneg _) (hq.nonneg _)

theorem truncate (hp : Channel μ P C) (hq : Channel μ Q C)
    (ht : 0 < T) (hc : 2*C ≤ T*ε) :
    (∫ q, |mixture μ P Q q - mixture μ (trim T P) (trim T Q) q| ∂μ.prod μ) ≤ ε := by
  have hi := compact_integrable (μ := μ.prod μ)
    (continuous_mixture (μ := μ) (continuous_power hp.continuous) hq.continuous)
  have hj := compact_integrable (μ := μ.prod μ)
    (continuous_mixture (μ := μ) hp.continuous (continuous_power hq.continuous))
  have hk := compact_integrable (μ := μ.prod μ)
    ((continuous_mixture (μ := μ) hp.continuous hq.continuous).sub
      (continuous_mixture (μ := μ) (continuous_trim T hp.continuous)
        (continuous_trim T hq.continuous))).abs
  have h := integral_mono (hk.const_mul T) (hi.add hj) (pair_error hp hq T)
  rw [integral_const_mul,integral_add' hi hj,integrate_left (continuous_power hp.continuous) hq,
    integrate_right hp (continuous_power hq.continuous)] at h
  exact le_of_mul_le_mul_left
    (h.trans ((add_le_add hp.moment.2 hq.moment.2).trans ((two_mul C).symm.le.trans hc))) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
