module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Grid.Step
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Dyadic

/-! Dyadic time units and the gain in the per-endpoint estimate.
Only monotonicity of the smoothed budget is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative

open MeasureTheory NearLeg Filter

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ} {m i j : ℕ}

def duration (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i : ℕ) :=
  ((2:ℝ)^i)^3 * width ν ρ i

def scale (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (m i : ℕ) :=
  (duration ν ρ i)^m / ((2:ℝ)^i)^3

theorem duration_pos (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (i : ℕ) :
    0 < duration ν ρ i := mul_pos (by positivity) (width_pos hν ρ i)

theorem scale_pos (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (m i : ℕ) :
    0 < scale ν ρ m i := div_pos (pow_pos (duration_pos hν _ _) _) (by positivity)

theorem duration_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i : ℕ) :
    duration ν ρ i = ((2:ℝ)^i)^(3-ρ) * budget ν ρ i := by
  rw [duration,budget,← mul_assoc,← Real.rpow_add (by positivity),sub_add_cancel]
  simp

theorem duration_mono (hν : IsFreeBoundaryState betaChi ν) (hρ : ρ < 3) :
    Monotone (duration ν ρ) := by
  intro i j hij
  rw [duration_eq,duration_eq]
  exact mul_le_mul (Real.rpow_le_rpow (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij) (by linarith)) (budget_mono _ _ hij)
    (budget_pos hν _ _).le (by positivity)

def gain (ρ : ℝ) (m : ℕ) := (3-ρ)*m-3

theorem scale_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (m i : ℕ) :
    scale ν ρ m i = ((2:ℝ)^i)^(gain ρ m) * (budget ν ρ i)^m := by
  rw [scale,gain,Real.rpow_sub (by positivity),
    Real.rpow_mul_natCast (by positivity),duration_eq,mul_pow,div_mul_eq_mul_div]
  simp

theorem scale_grow (hν : IsFreeBoundaryState betaChi ν) (ρ : ℝ) (m i j : ℕ) :
    ((2:ℝ)^j)^(gain ρ m) * scale ν ρ m i ≤ scale ν ρ m (j+i) := by
  rw [scale_eq,scale_eq,pow_add,Real.mul_rpow (by positivity) (by positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (budget_pos hν ρ i).le (budget_mono _ _ (by omega)) _) (by positivity)

theorem scale_mul (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (m i : ℕ) :
    ((2:ℝ)^i)^3 * scale ν ρ m i = (duration ν ρ i)^m := by
  rw [scale,mul_div_cancel₀ _ (by positivity)]

theorem scale_tuple (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ) (i : ℕ)
    (hm : 0 < m) :
    (((2:ℝ)^i)^3)^(m-1) * (width ν ρ i)^m = scale ν ρ m i := by
  rw [← mul_right_inj' (show ((2:ℝ)^i)^3 ≠ 0 by positivity),
    scale_mul,duration,mul_pow,← mul_assoc,← pow_succ',Nat.sub_add_cancel hm]

theorem exists_stride (hg : 0 < gain ρ m) :
    ∃ n : ℕ, 1 ≤ n ∧ 2 * penalty m ≤ ((2:ℝ)^n)^(gain ρ m) := by
  have hu := tendsto_rpow_atTop hg
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((hu.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).eventually
      (eventually_ge_atTop (2 * penalty m)))).exists
  exact ⟨n,hn,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative
end
