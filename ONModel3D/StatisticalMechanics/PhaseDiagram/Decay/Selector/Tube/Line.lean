module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! Sums over the integers of functions of the distance to a point, for the sums over one tube
in non-gaussianity/plateau/prism.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube

open Finset

/-- Every distance occurs at most twice. -/
theorem fold_le {f : ℕ → ℝ} (hf : ∀ h, 0 ≤ f h) (s : Finset ℤ) (x : ℤ) {T : Finset ℕ}
    (hT : ∀ t ∈ s, (t - x).natAbs ∈ T) : ∑ t ∈ s, f (t - x).natAbs ≤ 2 * ∑ h ∈ T, f h := by
  rw [← sum_fiberwise_of_maps_to hT, mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hf h)
  have h1 : #{t ∈ s | (t - x).natAbs = h} ≤ #{x + h, x - h} := card_le_card fun t ht => by
    have := (mem_filter.mp ht).2
    simp only [mem_insert, mem_singleton]
    omega
  exact_mod_cast h1.trans (card_le_two)

theorem card_close (s : Finset ℤ) (x : ℤ) (P : ℕ) : (#{t ∈ s | (t - x).natAbs < P} : ℝ) ≤ 2 * P := by
  have h := fold_le (f := fun _ => 1) (fun _ => zero_le_one) {t ∈ s | (t - x).natAbs < P} x
    (T := range P) fun t ht => mem_range.mpr (mem_filter.mp ht).2
  simpa using h

theorem sum_inv_sq {P : ℕ} (hP : 1 ≤ P) (n : ℕ) : ∑ h ∈ Ico P n, ((h : ℝ) ^ 2)⁻¹ ≤ 2 / P := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) (P - 1) n
  have he : Ioo (P - 1) n = Ico P n := by
    ext h
    simp only [mem_Ioo, mem_Ico]
    omega
  rw [he, Nat.cast_sub hP] at h
  simpa using h

/-- The inverse root of the distance, cut off at one. -/
def root (h : ℕ) : ℝ := (√(max h 1 : ℕ))⁻¹

theorem root_nonneg (h : ℕ) : 0 ≤ root h := inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem sum_root (P : ℕ) : ∑ h ∈ range P, root h ≤ 3 * √P := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    rcases Nat.eq_zero_or_pos P with rfl | hP
    · simp [root]
    · have hP' : (1 : ℝ) ≤ P := by exact_mod_cast hP
      rw [root, max_eq_left hP]
      have h1 := Real.sq_sqrt (zero_le_one.trans hP')
      have h2 := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (P + 1 : ℕ))
      have h3 : 0 < √(P : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have h4 : √((P + 1 : ℕ) : ℝ) ≤ 2 * √P := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, h1]
        push_cast
        linarith
      rw [← sub_nonneg]
      have h5 : 3 * √((P + 1 : ℕ) : ℝ) - (3 * √P + (√(P : ℝ))⁻¹) =
          (√P)⁻¹ * (3 * √((P + 1 : ℕ) : ℝ) * √P - 3 * √P ^ 2 - 1) := by
        field_simp
        ring
      rw [h5]
      refine mul_nonneg (by positivity) ?_
      push_cast at h2 h4 ⊢
      nlinarith [Real.sqrt_nonneg ((P : ℝ) + 1)]

/-- The four functions of one coordinate used for the shells of a tube. -/
theorem close_root (s : Finset ℤ) (x : ℤ) (P : ℕ) :
    ∑ t ∈ s, (if (t - x).natAbs < P then root (t - x).natAbs else 0) ≤ 6 * √P := by
  have h := fold_le (f := fun h => if h < P then root h else 0)
    (fun h => ite_nonneg (root_nonneg h) le_rfl) s x
    (T := range P ∪ image (fun t => (t - x).natAbs) s)
    fun t ht => mem_union_right _ (mem_image_of_mem _ ht)
  refine h.trans ?_
  have h1 : ∑ h ∈ range P ∪ image (fun t => (t - x).natAbs) s, (if h < P then root h else 0) =
      ∑ h ∈ range P, root h := by
    rw [← sum_filter]
    refine sum_congr (ext fun h => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_union, mem_range]
    tauto
  rw [h1]
  linarith [sum_root P]

theorem close_count (s : Finset ℤ) (x : ℤ) (P : ℕ) :
    ∑ t ∈ s, (if (t - x).natAbs < P then (1 : ℝ) else 0) ≤ 2 * P := by
  have h := card_close s x P
  rwa [← sum_boole] at h

theorem far_sum (s : Finset ℤ) (x : ℤ) {P : ℕ} (hP : 1 ≤ P) :
    ∑ t ∈ s, (if (t - x).natAbs < P then (P : ℝ)⁻¹ else P * (((t - x).natAbs : ℝ) ^ 2)⁻¹) ≤ 6 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have h1 : ∑ t ∈ s, (if (t - x).natAbs < P then (P : ℝ)⁻¹ else P * (((t - x).natAbs : ℝ) ^ 2)⁻¹) ≤
      ∑ t ∈ s, (P : ℝ)⁻¹ * (if (t - x).natAbs < P then (1 : ℝ) else 0) + ∑ t ∈ s, (P : ℝ) *
        (fun h : ℕ => if P ≤ h then ((h : ℝ) ^ 2)⁻¹ else 0) (t - x).natAbs := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    by_cases h : (t - x).natAbs < P
    · simp [h, not_le.mpr h]
    · simp [h, not_lt.mp h]
  refine h1.trans ?_
  rw [← mul_sum, ← mul_sum]
  have h2 := mul_le_mul_of_nonneg_left (close_count s x P) (inv_nonneg.mpr hP'.le)
  obtain ⟨n, hn⟩ : ∃ n, ∀ t ∈ s, (t - x).natAbs < n :=
    ⟨s.sup (fun t => (t - x).natAbs) + 1, fun t ht =>
      Nat.lt_succ_of_le (le_sup (f := fun t => (t - x).natAbs) ht)⟩
  have h3 := fold_le (f := fun h : ℕ => if P ≤ h then ((h : ℝ) ^ 2)⁻¹ else 0)
    (fun h => ite_nonneg (by positivity) le_rfl) s x (T := range n) fun t ht => mem_range.mpr (hn t ht)
  have h4 : ∑ h ∈ range n, (if P ≤ h then ((h : ℝ) ^ 2)⁻¹ else 0) = ∑ h ∈ Ico P n, ((h : ℝ) ^ 2)⁻¹ := by
    rw [← sum_filter]
    refine sum_congr (ext fun h => ?_) fun _ _ => rfl
    simp only [mem_filter, mem_range, mem_Ico]
    tauto
  rw [h4] at h3
  have h5 := mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left (sum_inv_sq hP n)
    zero_le_two)) hP'.le
  have h6 : (P : ℝ)⁻¹ * (2 * P) = 2 := by field_simp
  have h7 : (P : ℝ) * (2 * (2 / P)) = 4 := by field_simp; norm_num
  rw [h6] at h2
  rw [h7] at h5
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube
end
