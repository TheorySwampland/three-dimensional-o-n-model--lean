module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Power

/-! The microscopic bounds in the actual thermal unit are uniform
before choosing a critical cluster law or a dilation exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction

open Critical Filter MeasureTheory NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {s : Set ℝ}

theorem single_unit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hs : Unit.OnClusters ν S p s) (he : ∀ e ∈ s, e < 11/4) :
    ∃ U ≥ (1 : ℝ), ∀ M R K : ℕ, 0 < R → Single ν (Unit.T ν) M R K (11/4) U := by
  obtain ⟨d,c,_,hd,hc,hl⟩ := hs.lower_power hν hS hp he
  let b := c * Unit.p ν 1
  have hb : 0 < b := mul_pos hc (Unit.p_pos hν 1)
  refine ⟨max 1 (2/b),le_max_left ..,fun M R K hR =>
    single_bound hν hR (Unit.T_pos hν hR) (by norm_num) (le_max_left ..) ?_⟩
  have hr : 1 ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R from hR)
  have h := hl 1 R zero_lt_one hR
  rw [Nat.cast_one,Real.div_rpow zero_le_one (by positivity),Real.one_rpow,← mul_div_assoc,
    mul_one,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h
  have hp' := Unit.p_pos hν R
  have hu : b ≤ (R : ℝ)^(11/4:ℝ) * Unit.p ν R := by
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr hd.le) hp'.le)
  have hb' : 2 ≤ max 1 (2/b) * ((R : ℝ)^(11/4:ℝ) * Unit.p ν R) :=
    (div_le_iff₀ hb).mp (le_max_right ..) |>.trans
      (mul_le_mul_of_nonneg_left hu (by positivity))
  rw [div_le_iff₀ (Unit.T_pos hν hR),Unit.T]
  exact (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ (R : ℝ)^3)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction
