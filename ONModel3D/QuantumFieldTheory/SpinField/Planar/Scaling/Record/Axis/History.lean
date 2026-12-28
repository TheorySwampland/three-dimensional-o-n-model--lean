module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Regular
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! A common family of outer radii controls the ordinary and second
harmonic histories and the two-point function throughout each fixed
enlargement of the cube. A separate family controls upper growth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian Threshold Budget
open IntegerCharge.Growth (secondAmplitude secondAmplitude_eq)
open IntegerCharge.Growth.History (State mass Frequent)

variable {ν : State}

/-- The quantifier over fixed enlargements comes after the choice
of the records. All their ordinary inner radii are allowed. -/
theorem lower_history (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (η C : ℝ) (E : Set ℕ), 0 < η ∧ η ≤ 1/8 ∧ 1 ≤ C ∧ Frequent E ∧
      (∀ j ∈ E, Charge.Regular (boxSum ν) (3/2 + η) ((2 : ℝ)^(3/2 + η)) (2^j) ∧
        Charge.Regular (secondAmplitude ν) (-(5/2)) C (2^j)) ∧
      ∀ L : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ j ∈ E, ∀ x ∈ box (L * 2^j),
        c * boxDensity ν (2^j) ≤ twoPoint ν x := by
  obtain ⟨η,hη,hη',he⟩ := lower_records hν
  obtain ⟨C,hC,hb⟩ := IntegerCharge.Growth.History.regular hν
    (p := 3/2+η) (ρ := 5/2) (by linarith only [hη]) (by norm_num)
      (by norm_num) (by linarith only [hη])
  rw [secondAmplitude_eq]
  refine ⟨η,C,_,hη,hη',hC,he,?_,fun L => ?_⟩
  · intro j hj
    have hr : IsRecord (mass ν) (3/2 + η) j := hj
    refine ⟨fun r h₁ h₂ => ?_,hb j hr⟩
    have ht := hr.ratio_le (boxSum_pos hν) (boxSum_mono hν) (by positivity) h₁ h₂
    rw [Nat.cast_pow,Nat.cast_two]
    exact (div_le_iff₀ (boxSum_pos hν _)).mp ht
  · obtain ⟨c,hc,hl⟩ := Qualification.lower_at_record hν
      (show 0 < 3/2 + η by positivity) (3*L)
    refine ⟨c,hc,fun j hj x hx => (hl j hj).trans ?_⟩
    exact Charge.twoPoint_axis_le hν (by rw [Nat.mul_assoc]; exact Charge.Cube.l1_le hx)

theorem upper_history (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (η : ℝ) (E : Set ℕ), 0 < η ∧ η ≤ 1/8 ∧ Frequent E ∧
      ∀ j ∈ E, ∀ r : ℕ, 1 ≤ r → r ≤ 2^j →
        boxSum ν (2^j) / boxSum ν r ≤ (2:ℝ)^(2-η) * ((2:ℝ)^j / r)^(2-η) := by
  obtain ⟨η,hη,hη',he⟩ := upper_records hν
  refine ⟨η,_,hη,hη',he,fun j hj r hr hrj => ?_⟩
  have he' : IsRecord (-mass ν) (-(2-η)) j := hj
  have hij := (Nat.log_mono_right hrj).trans (Nat.log_pow (by decide : 1 < 2) j).le
  have hh := he' (Nat.log 2 r) hij
  have hb : mass ν (Nat.log 2 r) ≤ Real.logb 2 (boxSum ν r) :=
    Real.logb_le_logb_of_le one_lt_two (boxSum_pos hν _)
      (boxSum_mono hν (Nat.pow_log_le_self 2 (by omega)))
  have hl : Real.logb 2 r < (Nat.log 2 r : ℝ) + 1 := by
    rw [← Real.natFloor_logb_natCast,Nat.cast_two]
    exact Nat.lt_floor_add_one _
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  apply (Real.logb_le_logb one_lt_two (div_pos (boxSum_pos hν _) (boxSum_pos hν _))
    (by positivity)).mp
  rw [Real.logb_div (boxSum_pos hν _).ne' (boxSum_pos hν _).ne',
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow two_pos (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
    Real.logb_div (by positivity) hr'.ne', logb_two_pow]
  simp only [Pi.neg_apply,mass,dyadicLog] at hh hb
  linarith only [hh,hb,mul_le_mul_of_nonneg_left hl.le (show 0 ≤ 2-η by linarith only [hη'])]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
