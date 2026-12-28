module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.High

/-! Without a field estimate, packing from the unit scale bounds
the ordinary cost by a multiple of susceptibility divided by radius.
The strict critical upper exponent thus gives a uniform sublinear
bound at every temperature of the band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing

open Critical StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Weak (quotient)

theorem coarse :
    ∃ C > (0:ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ N L : ℕ, 4 ≤ L →
      ∀ j : ℕ, Cost (in_band hb) (C * quotient β (2^j)) N L j := by
  obtain ⟨A,hA,ha⟩ := fixed 0
  obtain ⟨B,hB,hb⟩ := fixed 1
  let C := max (1372*A) (2*B)
  have hC : 1372*A ≤ C := le_max_left ..
  have hD : 2*B ≤ C := le_max_right ..
  have hP : 0 < C := (by positivity : 0 < 1372*A).trans_le hC
  refine ⟨C,hP,fun β h N L hL j => ?_⟩
  have hβ := in_band h
  have h₀ : 1 ≤ quotient β (2^0) := by
    rw [quotient,pow_zero,Nat.cast_one,div_one]
    exact one_le_susceptibility (free_regular hβ).nonneg _
  have h₁ : 1/2 ≤ quotient β (2^1) := by
    rw [quotient,pow_one,Nat.cast_two]
    exact div_le_div_of_nonneg_right (one_le_susceptibility (free_regular hβ).nonneg _)
      zero_le_two
  have hf := ha β h N L (by omega)
  rcases lt_or_ge j 2 with hj | hj
  · interval_cases j
    · exact hf.mono ((show A ≤ C by linarith only [hA,hC]).trans
        (le_mul_of_one_le_right hP.le h₀))
    · exact (hb β h N L (by omega)).mono (le_trans
        (show B ≤ C*(1/2) by linarith only [hD]) (mul_le_mul_of_nonneg_left h₁ hP.le))
  · have hq := (quotient_pos hβ j).le
    exact (hf.compare hA.le hL hj (le_mul_of_one_le_right hq h₀)).mono
      (mul_le_mul_of_nonneg_right hC hq)

theorem sublinear :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi,
      ∀ N L : ℕ, 4 ≤ L → ∀ j : ℕ,
        Cost (in_band hb) (C * ((2:ℝ)^j)^(1-η)) N L j := by
  obtain ⟨A,hA,ha⟩ := coarse
  obtain ⟨η,B,hη,_,hB,h⟩ := Record.Axis.upper NonGaussian.Threshold.free_at_chi
  refine ⟨η,hη,A*B,mul_pos hA hB,fun β hb N L hL j => ?_⟩
  have hr : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hu : X β (2^j) ≤ B * ((2:ℝ)^j)^(2-η) := by
    have he := h _ hr
    rw [Nat.cast_pow,Nat.cast_two] at he
    refine le_trans ?_ he
    exact Finset.sum_le_sum fun x _ =>
      Threshold.free_twoPoint_mono (in_band hb).1.le hb.2 x
  refine (ha β hb N L hL j).mono ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hA.le
  rw [quotient,Nat.cast_pow,Nat.cast_two,div_le_iff₀ (by positivity),mul_assoc,
    ← Real.rpow_add_one (by positivity),show (1:ℝ)-η+1 = 2-η by ring]
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing
