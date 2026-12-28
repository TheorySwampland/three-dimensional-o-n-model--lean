module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Weighted
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A scale-independent moment estimate for the dyadic decomposition
of a posterior. The last smoothed term only uses the doubled moment.
The gain in each preceding term is summable over all smaller scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate

open MeasureTheory Finset

variable {p j m : ℕ} {r : ℝ}

theorem series (hr : 0 ≤ r) (hr' : r < 1) (m : ℕ) :
    (∑ i ∈ range (m+1), r^(m-i)) ≤ 1/(1-r) := by
  have he := sum_range_reflect (fun i => r^i) (m+1)
  simp only [Nat.add_sub_cancel] at he
  rw [he,← Nat.Ico_zero_eq_range]
  simpa only [pow_zero] using geom_sum_Ico_le_of_lt_one (m := 0) (n := m+1) hr hr'

theorem ratio (hr : r^(2*p) = 1/2) (hj : j ≤ m) :
    (r^(m-j))^(2*p) = (2:ℝ)^j / 2^m := by
  rw [← pow_mul,mul_comm (m-j),pow_mul,hr,one_div,inv_pow,
    pow_sub₀ _ (by norm_num) hj,mul_inv_rev,inv_inv,div_eq_mul_inv]

theorem dyadic (hp : 0 < p) {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
      [CompactSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ} {A : ℝ} {Y : Ω → ℝ} {Z : ℕ → Ω → ℝ},
      0 ≤ A → (∀ j ≤ m, Continuous (Z j)) →
      (∀ j ≤ m, ∀ x, 0 ≤ Z j x) → (∀ x, 0 ≤ Y x) →
      (∀ x, Y x ≤ Z m x + ∑ j ∈ range m, Z j x) →
      (∀ j < m, (∫ x, Z j x ∂μ) ≤ C*A*((2:ℝ)^j / 2^m)^(4*p)) →
      (∀ j ≤ m, (∫ x, Z j x^(2*p) ∂μ) ≤ (C*A*((2:ℝ)^m/2^j)^2)^(2*p)) →
      (∫ x, Y x^p ∂μ) ≤ (D*A)^p := by
  let r := (1/2:ℝ)^(((2*p:ℕ):ℝ)⁻¹)
  have hr : 0 < r := by unfold r; positivity
  have he : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hf : r^(2*p) = 1/2 := Real.rpow_inv_natCast_pow (by norm_num) (by positivity)
  let D := 1/(1-r)
  have hd : 1 ≤ D := (one_le_div (sub_pos.mpr he)).mpr (sub_le_self _ hr.le)
  have hd' := zero_lt_one.trans_le hd
  refine ⟨2*D*D*C + 1,by positivity,?_⟩
  intro Ω _ _ _ _ μ _ m A Y Z hA hZ hz hy hsum hl hh
  have hB := mul_nonneg hc hA
  have hs : (range (m+1)).Nonempty := ⟨m,mem_range.mpr (Nat.lt_succ_self _)⟩
  have hu (x : Ω) : Y x ≤ ∑ j ∈ range (m+1), Z j x := by
    rw [sum_range_succ,add_comm]
    exact hsum x
  have hstep (j : ℕ) (hj : j ∈ range (m+1)) :
      (∫ x, Z j x^p ∂μ) ≤ 2 * (C*A)^p * (r^(m-j))^(2*p) := by
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [ratio hf hj']
    have ht := hh j hj'
    rcases hj'.eq_or_lt with h | h
    · subst j
      rw [div_self (by positivity),one_pow,mul_one] at ht
      rw [div_self (by positivity),mul_one]
      exact terminal hp (hZ m le_rfl) (hz m le_rfl) hB ht
    have hx := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h.le
    refine interpolate hp hB (by positivity) ((div_le_one (by positivity)).mpr hx)
      (hZ j h.le) (hz j h.le) (hl j h) ?_
    rwa [inv_div]
  refine (gather hp hB hd hs (fun _ _ => pow_pos hr _)
    (fun _ _ => pow_le_one₀ hr.le he.le) (series hr.le he m)
    (fun _ hj => hZ _ (Nat.le_of_lt_succ (mem_range.mp hj)))
    (fun _ hj => hz _ (Nat.le_of_lt_succ (mem_range.mp hj))) hy hu hstep).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate
