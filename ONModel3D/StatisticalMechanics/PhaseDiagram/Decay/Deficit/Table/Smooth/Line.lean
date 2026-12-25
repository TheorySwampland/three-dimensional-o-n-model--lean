module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth.Average
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth.Node

/-! One dimensional even weights of bounded mass which keep the value at zero of
all polynomials of low degree, positive/branching.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth

open Finset Polynomial


/-- The uniform weight on the even points `2 y`, `|y| ≤ t`. -/
def uniform (t : ℕ) (x : ℤ) : ℝ := if Even x ∧ |x| ≤ 2*(t:ℤ) then (2*(t:ℝ)+1)⁻¹ else 0

theorem uniform_nonneg (t : ℕ) (x : ℤ) : 0 ≤ uniform t x := by
  unfold uniform; split_ifs <;> positivity

theorem uniform_le (t : ℕ) (x : ℤ) : uniform t x ≤ (2*(t:ℝ)+1)⁻¹ := by
  unfold uniform; split_ifs
  · exact le_rfl
  · positivity

theorem sum_uniform (t : ℕ) (X : Finset ℤ) (hX : Icc (-(2*(t:ℤ))) (2*t) ⊆ X) (f : ℤ → ℝ) :
    ∑ x ∈ X, uniform t x * f x = (2*(t:ℝ)+1)⁻¹ * total t f := by
  have h : X.filter (fun x => Even x ∧ |x| ≤ 2*(t:ℤ)) = (Icc (-(t:ℤ)) t).image (2 * ·) := by
    ext x
    simp only [mem_filter, mem_image, mem_Icc, abs_le]
    constructor
    · rintro ⟨-, ⟨y, rfl⟩, h1, h2⟩
      exact ⟨y, by omega, by ring⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      exact ⟨hX (mem_Icc.mpr (by omega)), even_two_mul y, by omega, by omega⟩
  simp only [uniform, ite_mul, zero_mul]
  rw [← sum_filter, h, sum_image (fun a _ b _ hab => by simpa using hab), ← mul_sum, sum_even]

theorem uniform_mass (t : ℕ) (X : Finset ℤ) : ∑ x ∈ X, uniform t x ≤ 1 := by
  have h := sum_uniform t (X ∪ Icc (-(2*(t:ℤ))) (2*t)) subset_union_right fun _ => 1
  have ht : total t (fun _ => 1) = 2*(t:ℝ)+1 := by simp [total]; ring
  simp only [mul_one] at h
  rw [ht, inv_mul_cancel₀ (by positivity)] at h
  exact h ▸ sum_le_sum_of_subset_of_nonneg subset_union_left fun x _ _ => uniform_nonneg t x

theorem uniform_step (t : ℕ) (X : Finset ℤ) :
    ∑ x ∈ X, |uniform t (x+2) - uniform t x| ≤ 2 * (2*(t:ℝ)+1)⁻¹ := by
  have hc : (0:ℝ) ≤ (2*(t:ℝ)+1)⁻¹ := by positivity
  have h : ∀ x : ℤ, |uniform t (x+2) - uniform t x| ≤
      (if x = 2*(t:ℤ) then (2*(t:ℝ)+1)⁻¹ else 0) + if x = -(2*(t:ℤ))-2 then (2*(t:ℝ)+1)⁻¹ else 0 := by
    intro x
    have he : Even (x+2) ↔ Even x := by simp
    by_cases h1 : x = 2*(t:ℤ)
    · rw [ite_eq_left h1]
      refine le_add_of_le_of_nonneg (abs_sub_le_of_nonneg_of_le (uniform_nonneg _ _) (uniform_le _ _)
        (uniform_nonneg _ _) (uniform_le _ _)) (by split_ifs <;> positivity)
    by_cases h2 : x = -(2*(t:ℤ))-2
    · rw [ite_eq_left h2]
      refine le_add_of_nonneg_of_le (by split_ifs; positivity) (abs_sub_le_of_nonneg_of_le
        (uniform_nonneg _ _) (uniform_le _ _) (uniform_nonneg _ _) (uniform_le _ _))
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
    have : uniform t (x+2) = uniform t x := by
      unfold uniform
      by_cases hx : Even x
      · have : |x+2| ≤ 2*(t:ℤ) ↔ |x| ≤ 2*(t:ℤ) := by
          obtain ⟨y, rfl⟩ := hx
          rw [abs_le, abs_le]; omega
        simp only [he, this]
      · simp [he, hx]
    rw [this, sub_self, abs_zero]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', two_mul (2*(t:ℝ)+1)⁻¹]
  have hi : ∀ p : Prop, ∀ [Decidable p], (if p then (2*(t:ℝ)+1)⁻¹ else 0) ≤ (2*(t:ℝ)+1)⁻¹ := by
    intro p _; split_ifs
    · exact le_rfl
    · exact hc
  exact add_le_add (hi _) (hi _)

/-- The extrapolated weight. -/
def line (q K : ℕ) (x : ℤ) : ℝ := ∑ i ∈ range K, coefficient q K i * uniform (q*(i+1)^2) x

theorem line_neg (q K : ℕ) (x : ℤ) : line q K (-x) = line q K x := by
  simp [line, uniform]

theorem line_support {q K : ℕ} {x : ℤ} (h : line q K x ≠ 0) : Even x ∧ |x| ≤ 2*(q*K^2 : ℕ) := by
  obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  have hu : uniform (q*(i+1)^2) x ≠ 0 := right_ne_zero_of_mul hne
  unfold uniform at hu
  split_ifs at hu with hx
  · refine ⟨hx.1, hx.2.trans ?_⟩
    have : q*(i+1)^2 ≤ q*K^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_range.mp hi) 2)
    exact_mod_cast Nat.mul_le_mul_left 2 this
  · exact absurd rfl hu

theorem line_moment {q K : ℕ} (hq : 0 < q) (X : Finset ℤ)
    (hX : Icc (-(2*((q*K^2 : ℕ):ℤ))) (2*(q*K^2 : ℕ)) ⊆ X) (P : ℝ[X]) (hP : P.degree < K) :
    ∑ x ∈ X, line q K x * P.eval (x:ℝ) = P.eval 0 := by
  obtain ⟨p, hp, hpt⟩ := exists_average K P hP
  have h0 : p.eval 0 = P.eval 0 := by simpa [total] using (hpt 0).symm
  rw [← h0, extrapolate hq K p hp]
  simp only [line, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_assoc]
  rw [← mul_sum, sum_uniform _ X, hpt, inv_mul_cancel_left₀ (by positivity)]
  · congr 2; simp [node]
  · refine (Icc_subset_Icc ?_ ?_).trans hX
    all_goals
      have : q*(i+1)^2 ≤ q*K^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_range.mp hi) 2)
      have : ((q*(i+1)^2 : ℕ):ℤ) ≤ (q*K^2 : ℕ) := by exact_mod_cast this
      linarith

theorem uniform_inverse {q : ℕ} (i : ℕ) :
    (2*((q*(i+1)^2 : ℕ):ℝ)+1)⁻¹ ≤ ((q:ℝ)+1)⁻¹ := by
  refine inv_anti₀ (by positivity) ?_
  push_cast
  have : (1:ℝ) ≤ ((i:ℝ)+1)^2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
  nlinarith [Nat.cast_nonneg (α := ℝ) q]

theorem line_mass {q : ℕ} (hq : 0 < q) (K : ℕ) (X : Finset ℤ) :
    ∑ x ∈ X, |line q K x| ≤ 2 * K := by
  calc ∑ x ∈ X, |line q K x| ≤ ∑ x ∈ X, ∑ i ∈ range K, 2 * uniform (q*(i+1)^2) x := by
        refine sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        rw [abs_mul, abs_of_nonneg (uniform_nonneg _ _)]
        exact mul_le_mul_of_nonneg_right (coefficient_le hq (mem_range.mp hi)) (uniform_nonneg _ _)
    _ = ∑ i ∈ range K, 2 * ∑ x ∈ X, uniform (q*(i+1)^2) x := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i ∈ range K, 2 * 1 := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (uniform_mass _ X) (by norm_num)
    _ = 2 * K := by simp [mul_comm]

theorem line_sup {q : ℕ} (hq : 0 < q) (K : ℕ) (x : ℤ) : |line q K x| ≤ 2 * K / (q+1) := by
  calc |line q K x| ≤ ∑ i ∈ range K, 2 * ((q:ℝ)+1)⁻¹ := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        rw [abs_mul, abs_of_nonneg (uniform_nonneg _ _)]
        exact mul_le_mul (coefficient_le hq (mem_range.mp hi))
          ((uniform_le _ _).trans (uniform_inverse i)) (uniform_nonneg _ _) (by norm_num)
    _ = 2 * K / (q+1) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem line_step {q : ℕ} (hq : 0 < q) (K : ℕ) (X : Finset ℤ) :
    ∑ x ∈ X, |line q K (x+2) - line q K x| ≤ 4 * K / (q+1) := by
  calc ∑ x ∈ X, |line q K (x+2) - line q K x|
      ≤ ∑ x ∈ X, ∑ i ∈ range K, 2 * |uniform (q*(i+1)^2) (x+2) - uniform (q*(i+1)^2) x| := by
        refine sum_le_sum fun x _ => ?_
        rw [line, line, ← sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_right (coefficient_le hq (mem_range.mp hi)) (abs_nonneg _)
    _ = ∑ i ∈ range K, 2 * ∑ x ∈ X, |uniform (q*(i+1)^2) (x+2) - uniform (q*(i+1)^2) x| := by
        rw [sum_comm]; simp only [mul_sum]
    _ ≤ ∑ i ∈ range K, 2 * (2 * ((q:ℝ)+1)⁻¹) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ((uniform_step _ X).trans
          (mul_le_mul_of_nonneg_left (uniform_inverse i) (by norm_num))) (by norm_num)
    _ = 4 * K / (q+1) := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth
end
