module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Medium

/-! At a long record the box ratio buys one full power and the record surplus. Keep this gain when passing from the volume clock to a point amplitude. -/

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

def Selected (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (v : ℕ) :=
  IsRecord (dyadicLog (boxSum ν)) (1+η) v

theorem Selected.weak (h : Selected ν η v) (hη : 0 ≤ η) :
    IsRecord (dyadicLog (boxSum ν)) (5/6) v :=
  IsRecord.of_le h (by linarith only [hη])

theorem Selected.ratio (h : Selected ν η v) (hν : IsFreeBoundaryState betaChi ν)
    (hj : j ≤ v) :
    boxSum ν (2^(v-j)) / boxSum ν (2^v) ≤ (2:ℝ)^(-(1+η)*j) := by
  apply (Real.logb_le_logb (by norm_num : (1:ℝ) < 2)
    (div_pos (boxSum_pos hν _) (boxSum_pos hν _)) (by positivity)).mp
  rw [Real.logb_div (boxSum_pos hν _).ne' (boxSum_pos hν _).ne',
    Real.logb_rpow (by norm_num) (by norm_num)]
  have ht := h (v-j) (Nat.sub_le _ _)
  rw [Nat.cast_sub hj] at ht
  unfold dyadicLog at ht
  linarith only [ht]

theorem point_from_volume {X Y : ℝ} (hj : j ≤ v)
    (h : ((2:ℝ)^(v-j))^3 * X ≤ Y * ((2:ℝ)^v)^3) :
    X ≤ Y * (2:ℝ)^((3:ℝ)*j) := by
  have he : ((2:ℝ)^v)^3 = ((2:ℝ)^(v-j))^3 * (2:ℝ)^((3:ℝ)*j) := by
    rw [Real.rpow_mul_natCast (by norm_num),Real.rpow_ofNat,pow_right_comm (2:ℝ) 3 j,← mul_pow,
      ← pow_add,Nat.sub_add_cancel hj]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((2:ℝ)^(v-j))^3)
  rw [he] at h
  exact h.trans_eq (by ring)

theorem Selected.unit (h : Selected ν η v) (hν : IsFreeBoundaryState betaChi ν)
    (hj : j ≤ v) :
    Layer.unit ν v j ≤ ((2:ℝ)^v)^3 * amplitude ν (2^v) * (2:ℝ)^(-(1+η)*j) := by
  rw [Layer.unit,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h.ratio hν hj)
    (mul_nonneg (by positivity) (amplitude_pos hν _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Profile
end
