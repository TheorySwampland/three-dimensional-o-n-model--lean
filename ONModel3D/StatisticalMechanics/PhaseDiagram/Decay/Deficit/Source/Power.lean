module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source.Steep
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The binomial expansion of a translation in the differences of single steps, and the
bounds of its terms after a gap along a steep normal, positive/highpass.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source

open MeasureTheory Finset
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Ratio.Trace.Shift

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {n : Normal} {a : Site}
  {T s w j : ℕ}

/-- The powers of one difference after `T` steps. -/
theorem power_bound (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n) (ha : IsStep a)
    (hT : 4 * j ≤ T) :
    IsBound ν n ((tau a - 1) ^ j * tau n.v ^ T) ((288 * j / T) ^ j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simpa using (tau_bound hr n).pow zero_le_one T
  have hq : 4 ≤ T / j := (Nat.le_div_iff_mul_le hj).mpr hT
  obtain ⟨l, hl⟩ : ∃ l, T / j = l + 2 := ⟨T / j - 2, by omega⟩
  have h1 := ((hn a ha).2 l).pow (by positivity) j
  have h2 : (l + 2) * j ≤ T := hl ▸ Nat.div_mul_le_self T j
  rw [mul_pow, ← pow_mul] at h1
  refine (raise hr h1 (by positivity) h2).mono (pow_le_pow_left₀ (by positivity) ?_ j)
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hT' : (0:ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have h3 : T < (l + 3) * j := by
    have := Nat.lt_div_mul_add hj (a := T)
    rw [hl] at this
    linarith
  have h4 : (T:ℝ) ≤ 2 * (l + 1) * j := by
    have h5 : T ≤ 2 * (l + 1) * j := by nlinarith
    exact_mod_cast h5
  rw [div_le_div_iff₀ (by positivity) hT']
  nlinarith

theorem power_factorial (j : ℕ) : (j:ℝ) ^ j ≤ 3 ^ j * j.factorial := by
  have h1 := Real.pow_div_factorial_le_exp (j:ℝ) (Nat.cast_nonneg j) j
  rw [div_le_iff₀ (by positivity)] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [← mul_one (j:ℝ), Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) j

/-- The binomial coefficient is paid by the differences. -/
theorem coefficient (hs : w ≤ 2 * s) (T : ℕ) :
    (w.choose j : ℝ) * (288 * j / T) ^ j ≤ (1728 * s / T) ^ j := by
  have h1 : (w.choose j : ℝ) ≤ (2 * s) ^ j / j.factorial := by
    refine (Nat.choose_le_pow_div j w).trans ?_
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ j) (by positivity)
    exact_mod_cast hs
  have h2 := power_factorial j
  have hf : (0:ℝ) < j.factorial := by positivity
  calc _ ≤ (2 * (s:ℝ)) ^ j / (j.factorial : ℝ) * (288 * (j:ℝ) / T) ^ j :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (576 * (s:ℝ) / T) ^ j * ((j:ℝ) ^ j / (j.factorial : ℝ)) := by
        rw [div_mul_eq_mul_div, mul_div_assoc', ← mul_pow, ← mul_pow]
        congr 2
        ring
    _ ≤ (576 * (s:ℝ) / T) ^ j * 3 ^ j := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rwa [div_le_iff₀ hf]
    _ = _ := by
        rw [← mul_pow]
        congr 1
        ring

/-- A product of powers of three differences. -/
def differ (u : Fin 3 → Site) (α : Fin 3 → ℕ) : Shifts := ∏ i, (tau (u i) - 1) ^ α i

/-- The orders of the expansion of a shift inside the cube of side `2 s`. -/
def orders (s : ℕ) : Finset (Fin 3 → ℕ) := Fintype.piFinset fun _ => range (2 * s + 1)

theorem mem_orders {α : Fin 3 → ℕ} : α ∈ orders s ↔ ∀ i, α i ≤ 2 * s := by
  simp [orders, Fintype.mem_piFinset]

theorem binomial (D : Shifts) (hs : w ≤ 2 * s) :
    (1 + D) ^ w = ∑ j ∈ range (2 * s + 1), (w.choose j : ℝ) • D ^ j := by
  rw [add_comm, add_pow]
  refine Eq.trans (sum_congr rfl fun j _ => ?_) (sum_subset (range_mono (by omega)) fun j _ hj => ?_)
  · rw [one_pow, mul_one, Algebra.smul_def, mul_comm, map_natCast]
  · rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

/-- The expansion of a translation in the differences of three steps. -/
theorem expand (u : Fin 3 → Site) (c : Site) {w : Fin 3 → ℕ} (hs : ∀ i, w i ≤ 2 * s) :
    tau (c + ∑ i, w i • u i) =
      ∑ α ∈ orders s, (∏ i, ((w i).choose (α i) : ℝ)) • (tau c * differ u α) := by
  have h1 : tau (∑ i, w i • u i) = ∏ i, (1 + (tau (u i) - 1)) ^ w i := by
    rw [Fin.sum_univ_three, Fin.prod_univ_three, tau_add, tau_add, tau_nsmul, tau_nsmul, tau_nsmul]
    simp only [add_sub_cancel]
  rw [tau_add, h1, prod_congr rfl fun i _ => binomial (tau (u i) - 1) (hs i), prod_univ_sum,
    mul_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [prod_smul, mul_smul_comm]
  rfl

theorem differ_bound (hr : IsReflectionPositiveState ν.toMeasure) (hn : Steep ν n)
    {u : Fin 3 → Site} (hu : ∀ i, IsStep (u i)) (hT : 8 * s ≤ T) {α : Fin 3 → ℕ}
    (hα : α ∈ orders s) : IsBound ν n (differ u α * tau n.v ^ (3 * T))
      (∏ i, (288 * α i / T : ℝ) ^ α i) := by
  have h (i : Fin 3) := power_bound (j := α i) hr hn (hu i)
    (by have := mem_orders.mp hα i; omega : 4 * α i ≤ T)
  have hp (i : Fin 3) : (0:ℝ) ≤ (288 * α i / T) ^ α i := by positivity
  have h1 := ((h 0).mul (h 1) (hp 0)).mul (h 2) (mul_nonneg (hp 0) (hp 1))
  rw [Fin.prod_univ_three]
  convert h1 using 1
  rw [differ, Fin.prod_univ_three]
  ring

/-- The bounded sum of all high orders. -/
theorem tail_sum {x : ℝ} (hx : 0 ≤ x) (hx' : 2 * x ≤ 1) (l s : ℕ) :
    ∑ α ∈ orders s, ∑ β ∈ orders s, (if l ≤ ∑ i, α i + ∑ i, β i then
      (∏ i, x ^ α i) * ∏ i, x ^ β i else 0) ≤ 64 * (2 * x) ^ l := by
  have h1 (α β : Fin 3 → ℕ) : (if l ≤ ∑ i, α i + ∑ i, β i then
      (∏ i, x ^ α i) * ∏ i, x ^ β i else 0) ≤
        (2 * x) ^ l * ((∏ i, (1/2:ℝ) ^ α i) * ∏ i, (1/2:ℝ) ^ β i) := by
    split_ifs with h
    · simp only [prod_pow_eq_pow_sum, ← pow_add]
      calc x ^ (∑ i, α i + ∑ i, β i) =
            (2 * x) ^ (∑ i, α i + ∑ i, β i) * (1/2) ^ (∑ i, α i + ∑ i, β i) := by
            rw [← mul_pow]
            congr 1
            ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) hx' h) (by positivity)
    · positivity
  have h2 : ∑ α ∈ orders s, ∏ i, (1/2:ℝ) ^ α i ≤ 8 := by
    rw [orders, ← prod_univ_sum _ fun _ j => (1/2:ℝ) ^ j, prod_const, card_univ, Fintype.card_fin]
    have h3 : ∑ j ∈ range (2 * s + 1), (1/2:ℝ) ^ j ≤ 2 := by
      have := geom_sum_eq (x := (1/2:ℝ)) (by norm_num) (2 * s + 1)
      rw [this, div_le_iff_of_neg (by norm_num)]
      have h4 : (0:ℝ) ≤ (1/2) ^ (2 * s + 1) := by positivity
      linarith
    exact (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) h3 3).trans (by norm_num)
  have h0 : 0 ≤ ∑ α ∈ orders s, ∏ i, (1/2:ℝ) ^ α i := sum_nonneg fun _ _ => by positivity
  refine (sum_le_sum fun α _ => sum_le_sum fun β _ => h1 α β).trans ?_
  simp only [← mul_sum, ← sum_mul]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (mul_le_mul h2 h2 h0 (by norm_num)).trans (by norm_num)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Source
end
