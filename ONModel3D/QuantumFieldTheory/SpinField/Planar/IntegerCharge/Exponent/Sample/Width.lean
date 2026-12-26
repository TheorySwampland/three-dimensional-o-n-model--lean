module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Window.Moment

/-! Relate each real width to its own dyadic gap. Convergence in the
outer index is used only after both widths have been fixed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open Critical NonGaussian Scaling Scaling.Collision Split Filter

variable {ν : State} {D α : ℝ}

theorem choose_width (hD : 1 ≤ D) (M : ℕ) {u : Spacing} (hu : u.val ≤ D / (2:ℝ)^M) :
    ∃ m ≥ M, Width D m u := by
  have hp : 0 < u.val := u.property
  have hx : ∃ n : ℕ, D ≤ (2:ℝ)^(M+n) * u.val := by
    obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_add_atTop_nat M)).eventually (eventually_ge_atTop (D / u.val))
      |>.exists
    refine ⟨n,?_⟩
    rw [Nat.add_comm]
    exact (div_le_iff₀ hp).mp hn
  classical
  refine ⟨M + Nat.find hx, Nat.le_add_right .., Nat.find_spec hx, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hx) with h | h
  · rw [h,Nat.add_zero]
    exact ((le_div_iff₀' (by positivity)).mp hu).trans (by linarith only [hD])
  have hy := lt_of_not_ge (Nat.find_min hx (Nat.sub_lt h Nat.one_pos))
  have hs : M + Nat.find hx = M + (Nat.find hx - 1) + 1 := by omega
  rw [hs,pow_succ,mul_comm _ (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left hy.le zero_le_two

theorem ratios (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hf : Log.Fixed (Log.excess ν) α) (hD : 1 ≤ D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ m : ℕ, ∀ u : Spacing, Width D m u →
      ∀ᶠ j : ℕ in atTop, c * u.val^α ≤ rate ν j / rate ν (j-m) ∧
        rate ν j / rate ν (j-m) ≤ C * u.val^α := by
  obtain ⟨K,_,hk⟩ := hf
  let c := -K - α * Real.logb 2 (2*D)
  refine ⟨(2:ℝ)^c, (2:ℝ)^K, by positivity, by positivity, fun m u hu => ?_⟩
  have hp : 0 < u.val := u.property
  have ht := (tendsto_sub_atTop_nat m).eventually (hk m)
  have hl := Real.logb_le_logb_of_le one_lt_two zero_lt_one (hD.trans hu.1)
  have hh := Real.logb_le_logb_of_le one_lt_two (by positivity) hu.2
  rw [Real.logb_mul (by positivity) hp.ne', Budget.logb_two_pow, Real.logb_one] at hl
  rw [Real.logb_mul (by positivity) hp.ne', Budget.logb_two_pow] at hh
  filter_upwards [ht, eventually_ge_atTop m] with j hj hm
  rw [Nat.sub_add_cancel hm,abs_le] at hj
  have hr := div_pos (rate_pos hν j) (rate_pos hν (j-m))
  rw [← Real.logb_le_logb one_lt_two (by positivity) hr,
    ← Real.logb_le_logb one_lt_two hr (by positivity),
    Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_div (rate_pos hν j).ne' (rate_pos hν (j-m)).ne', rate_log hν, rate_log hν,
    Real.logb_rpow_eq_mul_logb_of_pos zero_lt_two, Real.logb_rpow_eq_mul_logb_of_pos zero_lt_two,
    Real.logb_rpow_eq_mul_logb_of_pos hp, Real.logb_self_eq_one one_lt_two]
  unfold c
  constructor
  · linarith only [hj.2, mul_le_mul_of_nonneg_left hh ha.le]
  · linarith only [hj.1, mul_le_mul_of_nonneg_left hl ha.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
