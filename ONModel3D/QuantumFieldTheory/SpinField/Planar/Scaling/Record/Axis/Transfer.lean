module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition

/-! A uniform additive error on dyadic intervals costs only one
multiplicative constant on arbitrary pairs of integer radii. The
inner and outer radii are rounded in opposite directions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis

open NonGaussian Threshold Budget
open IntegerCharge.Growth.History (State mass)

variable {ν : State} {p D : ℝ} {r R : ℕ}

private theorem ratio_of_log (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (hr : 1 ≤ r) (hR : 1 ≤ R)
    (h : mass ν (Nat.clog 2 r) - mass ν (Nat.log 2 R) ≤
      D + p * ((Nat.clog 2 r : ℝ) - Nat.log 2 R)) :
    boxSum ν r / boxSum ν R ≤ (2 : ℝ)^(D+2*p) * ((r : ℝ) / R)^p := by
  have hx : Real.logb 2 (boxSum ν r) ≤ mass ν (Nat.clog 2 r) :=
    Real.logb_le_logb_of_le one_lt_two (boxSum_pos hν _)
      (boxSum_mono hν (Nat.le_pow_clog (by decide) r))
  have hy : mass ν (Nat.log 2 R) ≤ Real.logb 2 (boxSum ν R) :=
    Real.logb_le_logb_of_le one_lt_two (boxSum_pos hν _)
      (boxSum_mono hν (Nat.pow_log_le_self 2 (by omega)))
  have h₁ := clog_lt_logb_add_one hr
  have h₂ : Real.logb 2 R < (Nat.log 2 R : ℝ) + 1 := by
    rw [← Real.natFloor_logb_natCast, Nat.cast_two]
    exact Nat.lt_floor_add_one _
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  apply (Real.logb_le_logb one_lt_two (div_pos (boxSum_pos hν _) (boxSum_pos hν _))
    (by positivity)).mp
  rw [Real.logb_div (boxSum_pos hν _).ne' (boxSum_pos hν _).ne',
    Real.logb_mul (by positivity) (by positivity), Real.logb_rpow two_pos (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Real.logb_div hr'.ne' hR'.ne']
  linarith only [hx,hy,h,mul_le_mul_of_nonneg_left h₁.le hp,mul_le_mul_of_nonneg_left h₂.le hp]

theorem upper_of_dyadic (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (h : ∀ i j : ℕ, i ≤ j → mass ν j - mass ν i ≤ p * ((j : ℝ) - i) + D) :
    ∃ C : ℝ, 0 < C ∧ ∀ r R : ℕ, 1 ≤ r → r ≤ R →
      boxSum ν R / boxSum ν r ≤ C * ((R : ℝ) / r)^p := by
  refine ⟨(2 : ℝ)^(D+2*p),by positivity,fun r R hr hrR =>
    ratio_of_log hν hp (hr.trans hrR) hr ?_⟩
  rw [add_comm]
  exact h _ _ ((Nat.log_mono_right hrR).trans (Nat.log_le_clog 2 R))

theorem lower_of_dyadic (hν : IsFreeBoundaryState betaChi ν) (hp : 0 ≤ p)
    (h : ∀ i j : ℕ, i ≤ j → p * ((j : ℝ) - i) - D ≤ mass ν j - mass ν i) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℕ, Charge.Regular (boxSum ν) p C R := by
  let B := 2 + Real.logb 2 Critical.slidingConstant
  refine ⟨(2 : ℝ)^(max D B + 2*p),by positivity,fun R r hr hrR => ?_⟩
  refine (div_le_iff₀ (boxSum_pos hν R)).mp (ratio_of_log hν hp hr (hr.trans hrR) ?_)
  let i := Nat.clog 2 r
  let j := Nat.log 2 R
  change mass ν i - mass ν j ≤ max D B + p * ((i : ℝ) - j)
  rcases le_or_gt i j with hij|hij
  · linarith only [h i j hij,le_max_left D B]
  have hd : i ≤ j + 1 :=
    Nat.clog_le_of_le_pow (hrR.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) R).le)
  have he : (i : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (show i = j + 1 by omega)
  have hg : mass ν i - mass ν j ≤ B := by
    have hu : mass ν i - mass ν j ≤ 2 * ((i : ℝ)-j) + Real.logb 2 Critical.slidingConstant :=
      (dyadic_bounds (state_of_free hν)).2 hij.le
    unfold B
    linarith only [hu,he]
  exact hg.trans (le_add_of_le_of_nonneg (le_max_right ..)
    (mul_nonneg hp (sub_nonneg.mpr (Nat.cast_le.mpr hij.le))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis
