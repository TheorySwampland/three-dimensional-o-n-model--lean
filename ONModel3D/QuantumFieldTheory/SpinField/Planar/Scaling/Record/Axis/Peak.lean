module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Count
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Prefix

/-! The gain on the prefix maximum supplies many outer radii with a
strict lower exponent for their whole history. The strict absolute
upper power gives another such family with the upper exponent.
The argument does not identify these two families. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open Filter NonGaussian Threshold Budget
open IntegerCharge.Growth (prefixMaximum prefixMaximum_attained box_and_bubble_growth)
open IntegerCharge.Growth.History (State mass Frequent peak le_peak)

variable {ν : State}

private theorem prefix_peak (hν : IsFreeBoundaryState betaChi ν) {η ε c : ℝ}
    (hη : 0 < η) (he : 2*η ≤ ε) (hc : 0 < c)
    (h : ∀ R : ℕ, 2 ≤ R → c * (R : ℝ)^ε ≤ prefixMaximum ν R) (n : ℕ) (hn : 1 ≤ n) :
    η * n - (3/2 - Real.logb 2 c) ≤
      peak (fun j => mass ν j - (3/2 + η) * j) n := by
  have hR : 2 ≤ (2 : ℕ)^n := Nat.le_self_pow (by omega) 2
  obtain ⟨r,hr,hrR,heq⟩ := prefixMaximum_attained ν (show 1 ≤ 2^n by omega)
  have hh := h (2^n) hR
  rw [heq,Nat.cast_pow,Nat.cast_two] at hh
  have hl := Real.logb_le_logb_of_le one_lt_two (by positivity) hh
  rw [Real.logb_mul hc.ne' (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), logb_two_pow] at hl
  have hi := Nat.clog_le_of_le_pow hrR
  refine le_trans ?_ (le_peak _ hi)
  have hu := logb_div_le_dyadicLog_clog (boxSum_pos hν) (boxSum_mono hν)
    (by norm_num : (0 : ℝ) ≤ 3/2) hr
  unfold mass
  linarith only [hl,hu,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hη.le]

theorem lower_records (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ Frequent {j | IsRecord (mass ν) (3/2 + η) j} := by
  obtain ⟨ε,c,_,hε,hc,_,h⟩ := box_and_bubble_growth ν hν
  let η := min (ε/2) (1/8)
  have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
  have he : 2*η ≤ ε := by linarith only [show η ≤ ε/2 from min_le_left ..]
  have hg : Budget.Growth (mass ν) (Real.logb 2 Critical.slidingConstant) :=
    (dyadic_bounds (state_of_free hν)).2
  refine ⟨η,hη,min_le_right ..,frequent_of_peak
    (add_pos_of_pos_of_nonneg two_pos hg.nonneg) hη ?_
    (prefix_peak hν hη he hc (fun R hR => (h R hR).1))⟩
  intro j
  have hu := hg (Nat.le_succ j)
  rw [Nat.cast_succ] at hu
  linarith only [hu,hη]

theorem upper_records (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/8 ∧ Frequent {j | IsRecord (-mass ν) (-(2-η)) j} := by
  obtain ⟨ε,C,hε,hε',hC,h⟩ := upper hν
  refine ⟨ε/2,half_pos hε,by linarith only [hε'],
    frequent_of_peak (by norm_num : (0 : ℝ) < 2) (half_pos hε) ?_
      (D := Real.logb 2 C) ?_⟩
  · intro j
    have hm : mass ν j ≤ mass ν (j+1) :=
      dyadicLog_mono (boxSum_pos hν) (boxSum_mono hν) (Nat.le_succ j)
    simp only [Pi.neg_apply]
    linarith only [hm,hε]
  · intro n _
    refine le_trans ?_ (le_peak _ (le_refl n))
    have hu := Real.logb_le_logb_of_le one_lt_two (boxSum_pos hν _) (h (2^n) (one_le_pow₀ one_le_two))
    rw [Nat.cast_pow,Nat.cast_two,Real.logb_mul hC.ne' (by positivity),
      Real.logb_rpow_eq_mul_logb_of_pos (by positivity),logb_two_pow] at hu
    simp only [Pi.neg_apply,mass,dyadicLog]
    linarith only [hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
