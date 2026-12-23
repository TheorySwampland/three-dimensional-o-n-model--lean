module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Flow.Definition

/-! The weight for lost time as a power of the clock around one centre. It is at least a cubic polynomial of the clock and at most an exponentially small constant plus a square which vanishes at clock value one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory
open Bridge Threshold State Long.Cone.Flow
open Height.Wave (Space)
variable {c l z : ℝ} {n : ℕ}

theorem power_lower (hc : 1 ≤ c) (hl : 0 ≤ l) (hz : 0 ≤ z) (h : l*z/c ≤ 1) :
    1 - 2*l*z ≤ (1-l*z/c)^⌈c⌉₊ := by
  have hp : 0 < c := by linarith
  have hb := one_add_mul_le_pow (show -2 ≤ -(l*z/c) by linarith) ⌈c⌉₊
  rw [← sub_eq_add_neg] at hb
  refine le_trans ?_ hb
  have hn : (⌈c⌉₊:ℝ) ≤ 2*c := (Nat.ceil_lt_add_one hp.le).le.trans (by linarith)
  have hm := mul_le_mul_of_nonneg_right hn (show 0 ≤ l*z/c by positivity)
  rw [mul_assoc 2 c,mul_div_cancel₀ _ hp.ne'] at hm
  linarith

theorem power_cubic (hc : 1 ≤ c) (hl : 1/2 ≤ l) (hz : 0 ≤ z) (h : l*z/c ≤ 1) :
    (1-z)^2*(1-2*l*z) ≤ (1-l*z/c)^⌈c⌉₊ := by
  have hp : 0 ≤ (1-l*z/c)^⌈c⌉₊ := pow_nonneg (sub_nonneg.mpr h) _
  rcases le_total (1-2*l*z) 0 with hn | hn
  · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn).trans hp
  have h1 : z ≤ 1 := by nlinarith only [hl,hz,hn]
  refine le_trans (mul_le_of_le_one_left hn ?_) (power_lower hc (by linarith) hz h)
  nlinarith only [h1,hz]

theorem power_upper (hc : 1 ≤ c) (hl : 0 ≤ l) (hz : 0 ≤ z) (h : l*z/c ≤ 1) :
    (1-l*z/c)^⌈c⌉₊ ≤ Real.exp (-(l/2)) + 4*(1-z)^2 := by
  have hp : 0 < c := by linarith
  have h0 : 0 ≤ 1-l*z/c := sub_nonneg.mpr h
  have hy : 0 ≤ l*z/c := by positivity
  rcases le_total z (1/2) with hh | hh
  · refine (pow_le_one₀ h0 (by linarith)).trans ?_
    have := Real.exp_pos (-(l/2))
    nlinarith only [hh,this]
  have he : (1-l*z/c)^⌈c⌉₊ ≤ Real.exp (-(l/2)) := by
    refine (pow_le_pow_left₀ h0 (Real.one_sub_le_exp_neg _) _).trans ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hm := mul_le_mul_of_nonneg_right (Nat.le_ceil c) hy
    rw [mul_div_cancel₀ _ hp.ne'] at hm
    nlinarith only [hm,hh,hl]
  exact he.trans (le_add_of_nonneg_right (by positivity))

variable (S : Arrival) (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ)
  {φ : Space → ℝ} {r : ↥S.box → ℝ}

/-- The unit of a clock. -/
def unit : ℝ := ((2:ℝ)^v)^3 * Qualification.amplitude ν (2^v)

/-- The clock with one fixed window. -/
def tick (φ : Space → ℝ) (r : ↥S.box → ℝ) : ℝ :=
  (∑ y, φ (place v S.o y.val) * (S.q y-r y)) / unit ν v

theorem clocks_nil : clocks S ν v [] r = 1 := rfl
theorem clocks_cons (l : List (Space → ℝ)) :
    clocks S ν v (φ :: l) r = tick S ν v φ r * clocks S ν v l r := by
  rw [clocks,List.map_cons,List.prod_cons]
  rfl

theorem unit_pos (hν : IsFreeBoundaryState betaChi ν) : 0 < unit ν v :=
  mul_pos (by positivity) (Qualification.amplitude_pos hν _)

theorem tick_nonneg (hν : IsFreeBoundaryState betaChi ν) (hφ : ∀ x, 0 ≤ φ x) (hr : r ≤ S.q) :
    0 ≤ tick S ν v φ r :=
  div_nonneg (Finset.sum_nonneg fun y _ => mul_nonneg (hφ _) (sub_nonneg.mpr (hr y)))
    (unit_pos ν v hν).le

@[fun_prop] theorem continuous_tick : Continuous (tick S ν v φ) := by
  unfold tick
  fun_prop

/-- The total weight of a clock. -/
def total (φ : Space → ℝ) : ℝ := (∑ y : ↥S.box, φ (place v S.o y.val)) / unit ν v

/-- The normalised weight of the rooted loops. -/
def chance (φ : Space → ℝ) (y : ↥S.box) : ℝ := φ (place v S.o y.val) / unit ν v / total S ν v φ

theorem chance_nonneg (hν : IsFreeBoundaryState betaChi ν) (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ chance S ν v φ := fun _ => div_nonneg (div_nonneg (hφ _) (unit_pos ν v hν).le)
  (div_nonneg (Finset.sum_nonneg fun _ _ => hφ _) (unit_pos ν v hν).le)

theorem chance_sum (h : 0 < total S ν v φ) : ∑ y, chance S ν v φ y = 1 := by
  simp only [chance]
  rw [← Finset.sum_div,← Finset.sum_div]
  exact div_self h.ne'

theorem left_tick (n : ℕ) : left (chance S ν v φ) n S.q r =
    (1 - tick S ν v φ r / total S ν v φ)^n := by
  unfold left tick
  refine congrArg (fun t => (1-t)^n) ?_
  rw [Finset.sum_div,Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by rw [chance]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
