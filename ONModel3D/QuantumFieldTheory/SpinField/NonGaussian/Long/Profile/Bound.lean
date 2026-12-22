module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile.Ratio

/-! Use the smoothed time comparison with half of the record surplus. The resulting common exponent is strictly below two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile

open Filter MeasureTheory Budget Threshold Qualification
open Critical (Spacing pointDecayConstant pointDecayConstant_pos)
open NearLeg (width width_pos)
open Relative (duration duration_pos)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {η ρ ε γ C U p A : ℝ} {j v k : ℕ}

def gain (η : ℝ) := 2-η/2

theorem gain_lt (h : 0 < η) : gain η < 2 := by unfold gain; linarith

theorem gain_gt (h : η < 1/8) : 3/2 < gain η := by unfold gain; linarith

theorem Selected.smoothed (h : Selected ν η v) (hν : IsFreeBoundaryState betaChi ν)
    (hj : j ≤ v) (hU : 0 < U) (ht : Layer.Fast ν ρ U (η/2) j v) :
    width ν ρ (v-j) ≤ U * (2:ℝ)^(gain η * j) * amplitude ν (2^v) := by
  have hs := (ht j le_rfl).trans (mul_le_mul_of_nonneg_left (h.unit hν hj) (by positivity))
  have he := point_from_volume (X := width ν ρ (v-j))
    (Y := U * (2:ℝ)^((η/2)*j) * amplitude ν (2^v) * (2:ℝ)^(-(1+η)*j)) hj
    (hs.trans_eq (by ring))
  refine he.trans_eq ?_
  have hd : (2:ℝ)^(gain η * j) =
      (2:ℝ)^((η/2)*j) * (2:ℝ)^(-(1+η)*j) * (2:ℝ)^((3:ℝ)*j) := by
    simp only [← Real.rpow_add (by norm_num : (0:ℝ)<2),gain]
    ring_nf
  rw [hd]
  ring

theorem Selected.magnetic (h : Selected ν η v) (hν : IsFreeBoundaryState betaChi ν)
    (hη : 0 ≤ η) (hj : j ≤ v) (hA : 0 < A)
    (ha : A * (boxSum ν (2^v) / (2:ℝ)^(3*v)) ≤ axial ν (2^v)) :
    axial ν (2^(v-j)) ≤ pointDecayConstant/A * (2:ℝ)^(gain η*j) * axial ν (2^v) := by
  have hc := pointDecayConstant_pos
  have hh := (div_le_iff₀ (boxSum_pos hν _)).mp (h.ratio hν hj)
  rw [← mul_div_assoc,pow_mul, pow_right_comm,div_le_iff₀ (by positivity)] at ha
  have hg := axial_upper hν (by positivity : 0 < (2:ℕ)^(v-j))
  rw [Nat.cast_pow,Nat.cast_two,le_div_iff₀' (by positivity)] at hg
  have hi := point_from_volume (Y := pointDecayConstant/A * (2:ℝ)^(-(1+η)*j) * axial ν (2^v))
    hj ((hg.trans (mul_le_mul_of_nonneg_left hh hc.le)).trans (by
      rw [← le_div_iff₀' hA] at ha
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha (by positivity)) hc.le).trans_eq
        (by ring)))
  refine hi.trans ?_
  rw [mul_right_comm _ (axial ν _),mul_assoc (_/A),← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (by positivity)) (axial_pos hν _).le
  unfold gain
  linarith only [mul_nonneg hη (Nat.cast_nonneg (α := ℝ) j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile
end
