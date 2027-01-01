module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive

/-! Finite geometric cancellation controls the inverse of any unit density up to the requested coefficient order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset PowerSeries WordJet
open scoped Classical

variable {f g : Direction} {k n : ℕ}

theorem inverse_truncate (hf : constantCoeff f = 1) (k : ℕ) :
    testNorm k 1 f⁻¹ = testNorm k 1 (∑ i ∈ range (k+1), (1-f)^i) := by
  have h₁ := geom_sum_mul_neg (1-f) (k+1)
  rw [sub_sub_cancel] at h₁
  have hn := hf.trans_ne one_ne_zero
  have h₂ : f⁻¹ - (∑ i ∈ range (k+1), (1-f)^i) = (1-f)^(k+1)*f⁻¹ := by
    have ht := congrArg (· * f⁻¹) h₁
    rw [mul_assoc,mul_comm f,PowerSeries.inv_mul_cancel _ hn,mul_one,sub_mul,one_mul] at ht
    rw [ht]
    abel
  have h₃ : PowerSeries.X ^ (k+1) ∣ (1-f)^(k+1)*f⁻¹ :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd
      (X_dvd_iff.mpr (show constantCoeff (1-f) = 0 by rw [map_sub,map_one,hf,sub_self])) _) _
  rw [norm_sum,norm_sum]
  refine sum_congr rfl fun i hi => congrArg abs (sub_eq_zero.mp ?_)
  rw [← map_sub,h₂]
  exact X_pow_dvd_iff.mp h₃ i (mem_range.mp hi)

theorem inverse_bound (hf : constantCoeff f = 1) (k : ℕ) :
    testNorm k 1 f⁻¹ ≤ (k+1:ℝ)*(1 + testNorm k 1 f)^k := by
  rw [inverse_truncate hf k]
  have h₁ := apply_nonneg (testNorm k 1) f
  have h₂ : testNorm k 1 (1-f) ≤ 1 + testNorm k 1 f := by
    simpa only [test_one] using map_sub_le_add (testNorm k 1) 1 f
  have hh (i : ℕ) (hi : i ∈ range (k+1)) :
      testNorm k 1 ((1-f)^i) ≤ (1+testNorm k 1 f)^k := by
    refine le_trans ?_ (pow_le_pow_right₀ (le_add_of_nonneg_right h₁) (mem_range_succ_iff.mp hi))
    simpa only [prod_const, card_range] using prod_le (test_one k 1).le (range i)
      (fun _ => 1-f) (B := fun _ => 1 + testNorm k 1 f) (fun _ _ => h₂)
  refine (map_sum_le_sum _ _ _).trans ((sum_le_sum hh).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
