module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Screen.Power
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Budget.Dyadic.Log

/-! Control the growth on an arbitrary interval by the number of
successful blocks in its interior. Both margins have a fixed cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open Scaling.Thermal.Length
open Scaling.Thermal.Length.Remote.Screen
open NonGaussian.Budget (Segment dyadicLog logb_two_pow)

variable {β : Band} {l m k r j i : ℕ}

private theorem pair_lower (β : Band) (i : ℕ) :
    2 * dyadicLog (X β) i ≤ Real.logb 2 (pair β i) := by
  have hb := in_band β.property
  have ha : X β (2^i)^2 ≤ pair β i := by
    rw [sq]
    unfold pair
    exact mul_le_mul (mono hb (by omega)) (mono hb (by rw [pow_succ]; omega))
      (positive hb _).le (positive hb _).le
  have he := Real.logb_le_logb_of_le one_lt_two (pow_pos (positive hb _) 2) ha
  rwa [Real.logb_pow,Nat.cast_two] at he

private theorem pair_start (β : Band) (j : ℕ) :
    Real.logb 2 (pair β j) ≤ 2 * height + 2 * dyadicLog (X β) j := by
  have hb := in_band β.property
  have hp := positive hb (2^j)
  have ha : pair β j ≤ ((2:ℝ)^height * X β (2^j))^2 := by
    rw [sq]
    unfold pair
    rw [show 18*2^(j+1) = 36*2^j by ring]
    exact mul_le_mul (slide β (one_le_pow₀ one_le_two) (by decide) (by decide))
      (slide β (one_le_pow₀ one_le_two) (by decide) (by decide))
      (positive hb _).le (by positivity)
  have he := Real.logb_le_logb_of_le one_lt_two (pair_pos β j) ha
  rwa [Real.logb_pow,Nat.cast_two,Real.logb_mul (by positivity) hp.ne',
    logb_two_pow,mul_add] at he

private theorem margin (β : Band) (j r : ℕ) :
    Real.logb 2 (pair β (j+r)) ≤ height * (r:ℝ) + Real.logb 2 (pair β j) := by
  have he := Real.logb_le_logb_of_le one_lt_two (pair_pos β _) (pair_upper β j r)
  rwa [Real.logb_mul (by positivity) (pair_pos β j).ne',logb_two_pow,Nat.cast_mul] at he

/-- A dyadic susceptibility jump of size `x` across `d` scales
forces at least `(4*x - 3*d - reserve)/capacity` accepted blocks.
There is no record assumption on either endpoint. -/
theorem count (β : Band) (hk : 1 ≤ k) (h₀ : 2 * (Remote.Screen.price l * m) ≤ k)
    (hij : j+r+r ≤ i) :
    ∃ J, Sequence β l m k (j+r) (i-r) J ∧
      4 * (dyadicLog (X β) i - dyadicLog (X β) j) ≤
        3 * ((i:ℝ)-j) + reserve k r + (capacity k:ℝ)*J.length := by
  let d := i-r-(j+r)
  obtain ⟨J,hJ,hc⟩ := blocks β l m k (j+r) d hk h₀
  have hu : j+r+d = i-r := by dsimp [d]; omega
  rw [hu] at hJ hc
  refine ⟨J,hJ,?_⟩
  have hh := Real.logb_le_logb_of_le one_lt_two (pow_pos (pair_pos β _) 2) hc
  rw [Real.logb_mul (by positivity) (pow_pos (pair_pos β _) 2).ne',
    logb_two_pow,Real.logb_pow,Real.logb_pow] at hh
  have h₁ := margin β (i-r) r
  rw [Nat.sub_add_cancel (by omega : r ≤ i)] at h₁
  have hd : (j:ℝ)+d ≤ i := by exact_mod_cast (show j+d ≤ i by omega)
  unfold reserve capacity
  push_cast at hh ⊢
  linarith only [hd,hh,h₁,margin β j r,pair_lower β i,pair_start β j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
end
