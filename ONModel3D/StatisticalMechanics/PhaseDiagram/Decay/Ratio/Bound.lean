module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Chain
public import Mathlib.Algebra.Order.Chebyshev

/-! The square of the full chain, non-gaussianity/summable/triangle.md. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {n g : ℕ} {C ε : ℝ} {A : LinearMap.BilinForm ℝ E} {ξ : ℕ → E}
  {μ e : ℕ → ℝ} {R P L : E → ℕ → ℝ} {K : ℕ → E → ℝ} {f : ℕ → E}

/-- The error of replacing the reading by the flux at one end of a row. -/
noncomputable def shift (n g : ℕ) (R P : E → ℕ → ℝ) (f : ℕ → E) (i : ℕ) : ℝ :=
  if i + 2 * g < n then
    (R (f i) (i + 2 * g) - P (f i) (i + 2 * g)) - (R (f i) n - P (f i) n) else 0

theorem Chain.shift_sq (h : Chain n g C ε A ξ μ e R P L K) (hg : 1 ≤ g) (hf : Ordered A ξ n f) :
    ∑ i ∈ range n, shift n g R P f i ^ 2 ≤ 4 * C ^ 2 * ∑ j ∈ range n, μ j := by
  have hC := h.constant
  have hm (j : ℕ) (hj : j < n) : μ j ≤ ∑ j ∈ range n, μ j :=
    single_le_sum (fun j _ => h.cost j) (mem_range.mpr hj)
  rcases le_or_gt n (2 * g) with hn | hn
  · rw [sum_eq_zero]
    · exact mul_nonneg (by positivity) (sum_nonneg fun j _ => h.cost j)
    · intro i _
      rw [shift, ite_eq_right (by omega)]
      simp
  have hs : ∑ i ∈ range n, shift n g R P f i ^ 2 = ∑ i ∈ range (n - 2 * g),
      ((R (f i) (i + 2 * g) - P (f i) (i + 2 * g)) - (R (f i) n - P (f i) n)) ^ 2 := by
    rw [← sum_subset (range_subset_range.mpr (Nat.sub_le n (2 * g)))]
    · refine sum_congr rfl fun i hi => ?_
      rw [shift, ite_eq_left (by have := mem_range.mp hi; omega)]
    · intro i _ hi
      rw [shift, ite_eq_right (by have := mt mem_range.mpr hi; omega)]
      simp
  have h1 : ∑ i ∈ range (n - 2 * g),
      (R (f i) (i + 2 * g) - P (f i) (i + 2 * g)) ^ 2 ≤ C ^ 2 * ∑ j ∈ range n, μ j := by
    calc _ ≤ ∑ i ∈ range (n - 2 * g), C ^ 2 * μ (i + 2 * g) := by
          refine sum_le_sum fun i hi => ?_
          have hi := mem_range.mp hi
          refine (h.shell i (by omega) _ (h.past hf le_rfl (by omega)) (i + 2 * g)
            (by omega) (by omega)).trans ?_
          refine mul_le_mul ?_ (h.left _ (by omega)) ?_ (by positivity)
          · rw [sq]
            exact mul_le_mul_of_nonneg_left (h.single hf (by omega)) hC
          · exact h.error _
      _ = C ^ 2 * ∑ i ∈ range (n - 2 * g), μ (i + 2 * g) := (mul_sum _ _ _).symm
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← sum_image (s := range (n - 2 * g)) (g := fun k => k + 2 * g) (f := μ)
            (by intro a _ b _ h; simpa using h)]
          refine sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => h.cost j
          intro j hj
          obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
          exact mem_range.mpr (by have := mem_range.mp hk; omega)
  have h2 : ∑ i ∈ range (n - 2 * g), (R (f i) n - P (f i) n) ^ 2 ≤
      C ^ 2 * ∑ j ∈ range n, μ j := by
    have h3 := h.total hf (k := n - 2 * g) (by omega)
    rw [sum_range_succ] at h3
    have h4 : ∑ i ∈ range (n - 2 * g), K (n - 2 * g) (f i) ≤ C := by
      have := h.square (n - 2 * g) (f (n - 2 * g))
      linarith
    have h5 : e n ≤ ∑ j ∈ range n, μ j := by
      have := h.right (n - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.trans (hm _ (by omega))
    calc _ ≤ ∑ i ∈ range (n - 2 * g), C * K (n - 2 * g) (f i) * e n := by
          refine sum_le_sum fun i hi => ?_
          have hi := mem_range.mp hi
          exact h.shell (n - 2 * g) (by omega) _ (h.past hf hi.le (by omega)) n
            (by omega) le_rfl
      _ = C * (∑ i ∈ range (n - 2 * g), K (n - 2 * g) (f i)) * e n := by
          rw [mul_sum, sum_mul]
      _ ≤ _ := by
          rw [sq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left h4 hC) h5 (h.error _) (by positivity)
  rw [hs]
  calc _ ≤ ∑ i ∈ range (n - 2 * g), (2 * (R (f i) (i + 2 * g) - P (f i) (i + 2 * g)) ^ 2 +
        2 * (R (f i) n - P (f i) n) ^ 2) := sum_le_sum fun i _ => by
          nlinarith [sq_nonneg ((R (f i) (i + 2 * g) - P (f i) (i + 2 * g)) +
            (R (f i) n - P (f i) n))]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith

/-- The short part of each row. -/
theorem Chain.near_sq (h : Chain n g C ε A ξ μ e R P L K) (hf : Ordered A ξ n f) :
    ∑ i ∈ range n, (∑ j ∈ (range n).filter (fun j => i ≤ j ∧ j < i + 2 * g), A (f i) (ξ j)) ^ 2 ≤
      2 * g * (C * ∑ j ∈ range n, μ j + n * ε) := by
  calc _ ≤ ∑ i ∈ range n, 2 * (g:ℝ) * ∑ j ∈ range n, A (f i) (ξ j) ^ 2 := by
        refine sum_le_sum fun i _ => (sq_sum_le_card_mul_sum_sq).trans ?_
        refine mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
        · have : ((range n).filter (fun j => i ≤ j ∧ j < i + 2 * g)).card ≤ 2 * g := by
            refine (card_le_card (t := Ico i (i + 2 * g)) fun j hj => ?_).trans (by simp)
            exact mem_Ico.mpr (mem_filter.mp hj).2
          exact_mod_cast this
        · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    _ = 2 * (g:ℝ) * ∑ j ∈ range n, A (ξ j) (ξ j) := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun j hj => (hf.diagonal (mem_range.mp hj)).symm
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum fun j hj => h.diagonal j (mem_range.mp hj)).trans ?_
        rw [sum_add_distrib, ← mul_sum]
        simp

theorem Chain.split (h : Chain n g C ε A ξ μ e R P L K) (hg : 1 ≤ g) (hf : Ordered A ξ n f)
    {i : ℕ} (hi : i < n) : ∑ j ∈ range n, A (f i) (ξ j) =
      ∑ j ∈ (range n).filter (fun j => i ≤ j ∧ j < i + 2 * g), A (f i) (ξ j) +
        shift n g R P f i + ∑ j ∈ range n, future g μ P f i j * √(μ j) := by
  have hsplit : ∑ j ∈ range n, A (f i) (ξ j) =
      ∑ j ∈ (range n).filter (fun j => i ≤ j ∧ j < i + 2 * g), A (f i) (ξ j) +
        ∑ j ∈ Ico (i + 2 * g) n, A (f i) (ξ j) := by
    rw [← sum_filter_add_sum_filter_not (range n) (fun j => i ≤ j ∧ j < i + 2 * g)]
    congr 1
    symm
    refine sum_subset (fun j hj => ?_) fun j hj hj' => ?_
    · have := mem_Ico.mp hj
      exact mem_filter.mpr ⟨mem_range.mpr this.2, by omega⟩
    · have h1 := mem_filter.mp hj
      have h2 := mem_range.mp h1.1
      exact hf.lower i hi j (by have := mt mem_Ico.mpr hj'; omega)
  have hT : ∑ j ∈ range n, future g μ P f i j * √(μ j) =
      ∑ j ∈ Ico (i + 2 * g) n, (P (f i) j - P (f i) (j + 1)) := by
    symm
    refine (sum_congr rfl fun j hj => ?_).trans
      (sum_subset (fun j hj => mem_range.mpr (mem_Ico.mp hj).2) fun j hj hj' => ?_)
    · have hj := mem_Ico.mp hj
      rw [future, ite_eq_left hj.1]
      rcases (h.cost j).eq_or_lt with h0 | hp
      · have := h.step i hi _ (h.past hf le_rfl hi) j (by omega) hj.2
        rw [← h0, mul_zero] at this
        rw [← h0, pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg _))]
        simp
      · have := Real.sqrt_pos.mpr hp
        field_simp
    · have h2 := mem_range.mp hj
      rw [future, ite_eq_right (by have := mt mem_Ico.mpr hj'; omega), zero_mul]
  rw [hsplit, hT, add_assoc]
  congr 1
  rcases le_or_gt n (i + 2 * g) with hn | hn
  · rw [Ico_eq_empty (by omega), shift, ite_eq_right (by omega)]
    simp
  · rw [telescope _ hn.le, shift, ite_eq_left hn]
    have : ∑ j ∈ Ico (i + 2 * g) n, A (f i) (ξ j) =
        ∑ j ∈ Ico (i + 2 * g) n, (R (f i) j - R (f i) (j + 1)) :=
      sum_congr rfl fun j hj => by
        have hj := mem_Ico.mp hj
        exact h.read i j (by omega) hj.2 _ (h.past hf le_rfl hi)
    rw [this, telescope _ hn.le]
    ring

/-- One logarithm for the whole chain. -/
theorem Chain.bound (h : Chain n g C ε A ξ μ e R P L K) (hg : 1 ≤ g) :
    A (∑ j ∈ range n, ξ j) (∑ j ∈ range n, ξ j) ≤
      3 * (2 * g * (C * ∑ j ∈ range n, μ j + n * ε) + 4 * C ^ 2 * ∑ j ∈ range n, μ j +
        2 * (2 * C ^ 2) * Real.log (1 + n) * ∑ j ∈ range n, μ j) := by
  obtain ⟨f, hf⟩ := exists_ordered A h.symm ξ n h.positive
  have hp := hf.parseval (fun _ => 1)
  simp only [one_smul, mul_one] at hp
  rw [hp]
  have hT := upper_sq (n := n) (T := future g μ P f) (B := 2 * C ^ 2)
    (fun i j hj => ite_eq_right (by omega)) (fun k hk => h.rectangle hf hk) (fun j => √(μ j))
  rw [show ∑ j ∈ range n, √(μ j) ^ 2 = ∑ j ∈ range n, μ j from
    sum_congr rfl fun j _ => Real.sq_sqrt (h.cost j)] at hT
  have h1 := h.near_sq hf
  have h2 := h.shift_sq hg hf
  calc _ ≤ ∑ i ∈ range n, 3 * ((∑ j ∈ (range n).filter (fun j => i ≤ j ∧ j < i + 2 * g),
          A (f i) (ξ j)) ^ 2 + shift n g R P f i ^ 2 +
        (∑ j ∈ range n, future g μ P f i j * √(μ j)) ^ 2) := by
        refine sum_le_sum fun i hi => ?_
        rw [h.split hg hf (mem_range.mp hi)]
        generalize ∑ j ∈ (range n).filter (fun j => i ≤ j ∧ j < i + 2 * g), A (f i) (ξ j) = a
        generalize shift n g R P f i = b
        generalize ∑ j ∈ range n, future g μ P f i j * √(μ j) = c
        nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib]
        linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
