module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Bound

/-! Pass to the same finite-volume cubic estimate with the endpoint
still in the third box. The multiplier and the lower bound for its
two-point function are fixed before choosing the order of marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward

open MeasureTheory Filter Bridge Threshold
open ResidencePower (near far extent shell Cubic eventually_marked)
open Qualification (amplitude amplitude_pos)
open NearLeg (budget budget_pos budget_floor budget_regular)
open Critical (slidingConstant slidingConstant_pos)
open StatisticalMechanics.PhaseDiagram.XY (freeLaw)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ C d : ℝ}

theorem endpoint_cubic (hν : IsFreeBoundaryState betaChi ν)
    (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (hC : 0 < C) (hd : 0 < d) (B : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ i, Charge.Regular (amplitude ν) (-ρ) C (2^i) →
      ∀ b ∈ far (B+2) (2^i), d * boxDensity ν (2^i) ≤ twoPoint ν b →
        ∀ᶠ r : ℕ in atTop, Cubic (freeLaw betaChi (box r)) b (near (2^i)) (far B (2^i))
          (shell B (2^i)) (M * (((↑(2^i:ℕ):ℝ)^3)*amplitude ν (2^i))^3) := by
  obtain ⟨Z,hZ,hh⟩ := NearLeg.control hν hρ hρ'
  obtain ⟨m,ho,hm,_,hg⟩ := NearLeg.exists_order hρ' 3
  obtain ⟨L,P,s⟩ := NearLeg.exists_scale hg
  obtain ⟨K,hK,h⟩ := NearLeg.separated_charge hν hρ m (extent B)
  let U := NearLeg.factor + Z * slidingConstant
  let A := max (K * U / d) (1 / amplitude ν 1 ^ m)
  have hu : 0 < U := add_pos NearLeg.factor_pos
    (mul_pos (zero_lt_one.trans_le hZ) slidingConstant_pos)
  have ha : 0 < A := (div_pos (mul_pos hK hu) hd).trans_le (le_max_left _ _)
  have he : 1 ≤ extent B := by unfold extent; omega
  have hP := s.pos
  let W := 2 * (A*C^m)
  have hw : 0 < W := by unfold W; positivity
  refine ⟨(1 + P * (L:ℝ)^((3-ρ)*m)) * (W^(1/(m:ℝ)) * (extent B:ℝ)^3)^3,
    by have : 0 < extent B := he; positivity,fun i hi b hb hd' => ?_⟩
  let V := (↑(extent B * 2^i:ℕ):ℝ)^ρ * amplitude ν (2^i)
  have hv : budget ν ρ i ≤ C * V := by
    refine (budget_regular hi).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ hρ)
        (amplitude_pos hν _).le) hC.le)
    exact_mod_cast (Nat.le_mul_of_pos_left (2^i) he)
  have hp := budget_pos hν ρ i
  have ht := pow_le_pow_left₀ hp.le hv m
  rw [mul_pow] at ht
  have ha' : 1 ≤ A*C^m * V^m := by
    have h₀ := amplitude_pos hν 1
    rw [mul_assoc]
    refine ((div_le_iff₀ (pow_pos h₀ m)).mp
      (show 1 / amplitude ν 1 ^ m ≤ A from le_max_right _ _)).trans ?_
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ h₀.le
      (budget_floor ν ρ i) m).trans ht) ha.le
  have hmarks : ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, 1 ≤ l → l ≤ extent B * 2^i →
      Occupation.SeparatedCharge ν 0 ((fun _ : ℕ => b) n) (shell B (2^i)) m l
        (A*C^m * V^m * ((l:ℝ)^(-ρ))^m * twoPoint ν b) := by
    refine Eventually.of_forall fun _ l hl hL X Y h₁ h₂ h₃ h₄ =>
      (h (window_marks hν hZ hh hb) l hl hL X Y h₁ h₂ h₃ h₄).trans ?_
    have hx := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^i)
    have hb' : K * U * boxDensity ν (2^i) ≤ A * twoPoint ν b := by
      have hh := (div_le_iff₀ hd).mp (show K * U / d ≤ A from le_max_left _ _)
      exact (mul_le_mul_of_nonneg_right hh hx.le).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hd' ha.le)
    have hg' := mul_le_mul ht hb' (by positivity) ((pow_nonneg hp.le m).trans ht)
    have hfinal := mul_le_mul_of_nonneg_right hg' (show 0 ≤ ((l:ℝ)^(-ρ))^m by positivity)
    change K * _ * _ * (U * _) ≤ _
    convert hfinal using 1 <;> ring
  have hh' := eventually_marked (b := fun _ => b) hν
    (E := near (2^i)) (F := far B (2^i)) Finset.subset_union_left Finset.subset_union_right ho ha' hmarks
  obtain ⟨_,hh'⟩ := (eventually_curry_iff.mp hh').exists
  filter_upwards [hh'] with r hr
  rw [← mul_assoc 2] at hr
  exact hr.cubic s hm (by positivity) (amplitude_pos hν _) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward
end
