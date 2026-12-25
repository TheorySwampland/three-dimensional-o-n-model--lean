module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic

/-! A strictly upper triangular matrix whose rectangles above every cut have
bounded square sums has norm at most the square root of a logarithm,
non-gaussianity/summable/triangle.md, (2). -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset

/-- The total weight of the cuts between two indices. -/
def cuts (u v : ℕ → ℝ) (i j : ℕ) : ℝ := ∑ k ∈ Ico i j, (u k ^ 2 + v (k + 1) ^ 2)

theorem cuts_nonneg (u v : ℕ → ℝ) (i j : ℕ) : 0 ≤ cuts u v i j :=
  sum_nonneg fun _ _ => by positivity

theorem column_log (u : ℕ → ℝ) {x : ℝ} (hx : 0 < x) (j : ℕ) :
    ∑ i ∈ range j, u i ^ 2 / (x + ∑ k ∈ Ico i j, u k ^ 2) ≤
      Real.log ((x + ∑ k ∈ range j, u k ^ 2) / x) := by
  have key (m : ℕ) (hm : m ≤ j) :
      ∑ i ∈ Ico (j - m) j, u i ^ 2 / (x + ∑ k ∈ Ico i j, u k ^ 2) ≤
        Real.log ((x + ∑ k ∈ Ico (j - m) j, u k ^ 2) / x) := by
    induction m with
    | zero => simp [hx.ne']
    | succ m ih =>
      have h1 : j - (m + 1) < j := by omega
      have h2 : j - (m + 1) + 1 = j - m := by omega
      rw [sum_eq_sum_Ico_succ_bot h1, sum_eq_sum_Ico_succ_bot h1, h2]
      have hs : 0 ≤ ∑ k ∈ Ico (j - m) j, u k ^ 2 := sum_nonneg fun _ _ => by positivity
      have hu := sq_nonneg (u (j - (m + 1)))
      have hB : 0 < x + ∑ k ∈ Ico (j - m) j, u k ^ 2 := by linarith
      have hA : 0 < x + (u (j - (m + 1)) ^ 2 + ∑ k ∈ Ico (j - m) j, u k ^ 2) := by linarith
      have hl := Real.log_le_sub_one_of_pos (div_pos hB hA)
      rw [Real.log_div hB.ne' hA.ne'] at hl
      have ih := ih (by omega)
      rw [Real.log_div hB.ne' hx.ne'] at ih
      rw [Real.log_div hA.ne' hx.ne']
      have he : u (j - (m + 1)) ^ 2 / (x + (u (j - (m + 1)) ^ 2 + ∑ k ∈ Ico (j - m) j, u k ^ 2)) =
          1 - (x + ∑ k ∈ Ico (j - m) j, u k ^ 2) /
            (x + (u (j - (m + 1)) ^ 2 + ∑ k ∈ Ico (j - m) j, u k ^ 2)) := by
        field_simp
        ring
      rw [he]
      linarith
  have := key j le_rfl
  rwa [Nat.sub_self, ← range_eq_Ico] at this

/-- The tangent of the logarithm at `1 + n`. -/
theorem mul_log_le {x : ℝ} (hx : 0 < x) (n : ℕ) :
    x * Real.log ((x + 1) / x) ≤ x * Real.log (1 + n) + (1 - n * x) / (1 + n) := by
  have hn : (0 : ℝ) < 1 + n := by positivity
  have h := Real.log_le_sub_one_of_pos (x := (x + 1) / x / (1 + n)) (by positivity)
  rw [Real.log_div (by positivity) hn.ne'] at h
  have h2 := mul_le_mul_of_nonneg_left h hx.le
  have he : x * ((x + 1) / x / (1 + n) - 1) = (1 - n * x) / (1 + n) := by
    field_simp
    ring
  rw [he] at h2
  linarith

variable {n : ℕ} {T : ℕ → ℕ → ℝ} {B : ℝ}

/-- The unit form of the estimate. -/
theorem unit_form (hT : ∀ i j, j ≤ i → T i j = 0)
    (hB : ∀ k < n, ∑ i ∈ range (k + 1), ∑ j ∈ Ico (k + 1) n, T i j ^ 2 ≤ B)
    (u v : ℕ → ℝ) (hu : ∑ i ∈ range n, u i ^ 2 ≤ 1) (hv : ∑ i ∈ range n, v i ^ 2 = 1) :
    (∑ i ∈ range n, ∑ j ∈ range n, u i * T i j * v j) ^ 2 ≤ 2 * B * Real.log (1 + n) := by
  have hB0 : 0 ≤ B := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hv
    · exact (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans (hB 0 hn)
  -- the weighted square sum
  have hc : ∑ i ∈ range n, ∑ j ∈ range n, T i j ^ 2 * cuts u v i j ≤ 2 * B := by
    have hterm (i j : ℕ) (hj : j ∈ range n) : T i j ^ 2 * cuts u v i j =
        ∑ k ∈ range n, if i ≤ k ∧ k < j then T i j ^ 2 * (u k ^ 2 + v (k + 1) ^ 2) else 0 := by
      rw [cuts, mul_sum, ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext k
      have := mem_range.mp hj
      simp only [mem_Ico, mem_filter, mem_range]
      omega
    calc ∑ i ∈ range n, ∑ j ∈ range n, T i j ^ 2 * cuts u v i j
        = ∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
            if i ≤ k ∧ k < j then T i j ^ 2 * (u k ^ 2 + v (k + 1) ^ 2) else 0 :=
          sum_congr rfl fun i _ => sum_congr rfl fun j hj => hterm i j hj
      _ = ∑ k ∈ range n, ∑ i ∈ range n, ∑ j ∈ range n,
            if i ≤ k ∧ k < j then T i j ^ 2 * (u k ^ 2 + v (k + 1) ^ 2) else 0 := by
          rw [show (∑ i ∈ range n, ∑ j ∈ range n, ∑ k ∈ range n,
            if i ≤ k ∧ k < j then T i j ^ 2 * (u k ^ 2 + v (k + 1) ^ 2) else 0) =
            ∑ i ∈ range n, ∑ k ∈ range n, ∑ j ∈ range n,
            if i ≤ k ∧ k < j then T i j ^ 2 * (u k ^ 2 + v (k + 1) ^ 2) else 0 from
              sum_congr rfl fun i _ => sum_comm]
          exact sum_comm
      _ ≤ ∑ k ∈ range n, (u k ^ 2 + if k + 1 < n then v (k + 1) ^ 2 else 0) * B := by
          refine sum_le_sum fun k hk => ?_
          have hk := mem_range.mp hk
          have he : ∑ i ∈ range n, ∑ j ∈ range n,
              (if i ≤ k ∧ k < j then T i j ^ 2 * (u k ^ 2 + v (k + 1) ^ 2) else 0) =
              (u k ^ 2 + v (k + 1) ^ 2) *
                ∑ i ∈ range (k + 1), ∑ j ∈ Ico (k + 1) n, T i j ^ 2 := by
            rw [mul_sum, ← sum_subset (s₁ := range (k + 1)) (s₂ := range n)]
            · refine sum_congr rfl fun i hi => ?_
              have hi := mem_range.mp hi
              rw [mul_sum, ← sum_subset (s₁ := Ico (k + 1) n) (s₂ := range n)]
              · refine sum_congr rfl fun j hj => ?_
                have hj := mem_Ico.mp hj
                rw [ite_eq_left ⟨by omega, by omega⟩, mul_comm]
              · intro j hj
                exact mem_range.mpr (mem_Ico.mp hj).2
              · intro j hj hj'
                have := mem_range.mp hj
                exact ite_eq_right fun h => hj' (mem_Ico.mpr ⟨h.2, this⟩)
            · exact range_subset_range.mpr hk
            · intro i _ hi
              exact sum_eq_zero fun j _ =>
                ite_eq_right fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h.1))
          rw [he]
          by_cases hkn : k + 1 < n
          · rw [ite_eq_left hkn]
            exact mul_le_mul_of_nonneg_left (hB k hk) (by positivity)
          · rw [Ico_eq_empty (by omega)]
            simp only [sum_empty, sum_const_zero, mul_zero, ite_eq_right hkn, add_zero]
            positivity
      _ ≤ 2 * B := by
          rw [← sum_mul, sum_add_distrib]
          refine mul_le_mul_of_nonneg_right ?_ hB0
          have : ∑ k ∈ range n, (if k + 1 < n then v (k + 1) ^ 2 else 0) ≤ 1 := by
            rw [← sum_filter, ← hv]
            rw [← sum_image (s := (range n).filter (fun k => k + 1 < n)) (g := fun k => k + 1)
              (f := fun k => v k ^ 2) (by intro a _ b _ h; simpa using h)]
            refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _
            intro j hj
            obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
            exact mem_range.mpr (mem_filter.mp hk).2
          linarith
  -- the column sums
  have hl : ∑ i ∈ range n, ∑ j ∈ range n,
      (if i < j then u i ^ 2 * v j ^ 2 / cuts u v i j else 0) ≤ Real.log (1 + n) := by
    rw [sum_comm]
    have hj (j : ℕ) (hj : j ∈ range n) : ∑ i ∈ range n,
        (if i < j then u i ^ 2 * v j ^ 2 / cuts u v i j else 0) ≤
          v j ^ 2 * Real.log (1 + n) + (1 - n * v j ^ 2) / (1 + n) := by
      have hjn := mem_range.mp hj
      rcases eq_or_ne (v j) 0 with h0 | h0
      · simp only [h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_div, ite_self, sum_const_zero, zero_mul, sub_zero, zero_add]
        positivity
      have hx : 0 < v j ^ 2 := by positivity
      refine le_trans ?_ (mul_log_le hx n)
      have hsub : ∑ i ∈ range n, (if i < j then u i ^ 2 * v j ^ 2 / cuts u v i j else 0) =
          ∑ i ∈ range j, u i ^ 2 * v j ^ 2 / cuts u v i j := by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [mem_filter, mem_range]
        omega
      rw [hsub]
      calc ∑ i ∈ range j, u i ^ 2 * v j ^ 2 / cuts u v i j
          ≤ ∑ i ∈ range j, v j ^ 2 * (u i ^ 2 / (v j ^ 2 + ∑ k ∈ Ico i j, u k ^ 2)) := by
            refine sum_le_sum fun i hi => ?_
            have hij := mem_range.mp hi
            rw [mul_comm (u i ^ 2), mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hx.le
            refine div_le_div_of_nonneg_left (sq_nonneg _) ?_ ?_
            · have : 0 ≤ ∑ k ∈ Ico i j, u k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
              linarith
            · rw [cuts, sum_add_distrib, add_comm]
              refine add_le_add le_rfl ?_
              have hm : j - 1 ∈ Ico i j := mem_Ico.mpr ⟨by omega, by omega⟩
              have := single_le_sum (f := fun k => v (k + 1) ^ 2)
                (fun _ _ => sq_nonneg _) hm
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using this
        _ = v j ^ 2 * ∑ i ∈ range j, u i ^ 2 / (v j ^ 2 + ∑ k ∈ Ico i j, u k ^ 2) :=
            (mul_sum _ _ _).symm
        _ ≤ v j ^ 2 * Real.log ((v j ^ 2 + ∑ k ∈ range j, u k ^ 2) / v j ^ 2) :=
            mul_le_mul_of_nonneg_left (column_log u hx j) hx.le
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hx.le
            · have : 0 ≤ ∑ k ∈ range j, u k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
              positivity
            · refine div_le_div_of_nonneg_right ?_ hx.le
              have := sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hjn.le)
                (fun i _ _ => sq_nonneg (u i))
              linarith
    refine (sum_le_sum hj).trans ?_
    rw [sum_add_distrib, ← sum_mul, hv, ← sum_div, sum_sub_distrib, ← mul_sum, hv]
    simp
  -- Schwarz over the pairs above the diagonal
  have hs := sum_mul_sq_le_sq_mul_sq (range n ×ˢ range n)
    (fun p => T p.1 p.2 * √(cuts u v p.1 p.2))
    (fun p => if p.1 < p.2 then u p.1 * v p.2 / √(cuts u v p.1 p.2) else 0)
  have h1 : ∑ p ∈ range n ×ˢ range n, T p.1 p.2 * √(cuts u v p.1 p.2) *
      (if p.1 < p.2 then u p.1 * v p.2 / √(cuts u v p.1 p.2) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range n, u i * T i j * v j := by
    rw [sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hij : i < j
    · rw [ite_eq_left hij]
      rcases eq_or_ne (cuts u v i j) 0 with h0 | h0
      · have hm : j - 1 ∈ Ico i j := mem_Ico.mpr ⟨by omega, by omega⟩
        have h2 := (sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).mp h0 _ hm
        have h3 : v j ^ 2 = 0 := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h2
          nlinarith [sq_nonneg (u (j - 1)), sq_nonneg (v j)]
        have h4 : v j = 0 := by simpa using h3
        simp [h4]
      · have : 0 < √(cuts u v i j) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (cuts_nonneg u v i j) h0.symm)
        field_simp
    · simp [hij, hT i j (not_lt.mp hij)]
  have h2 : ∑ p ∈ range n ×ˢ range n, (T p.1 p.2 * √(cuts u v p.1 p.2)) ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n, T i j ^ 2 * cuts u v i j := by
    rw [sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_pow, Real.sq_sqrt (cuts_nonneg u v i j)]
  have h3 : ∑ p ∈ range n ×ˢ range n,
      (if p.1 < p.2 then u p.1 * v p.2 / √(cuts u v p.1 p.2) else 0) ^ 2 =
      ∑ i ∈ range n, ∑ j ∈ range n,
        (if i < j then u i ^ 2 * v j ^ 2 / cuts u v i j else 0) := by
    rw [sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [div_pow, mul_pow, Real.sq_sqrt (cuts_nonneg u v i j)]
    · simp
  rw [h1, h2, h3] at hs
  refine hs.trans (mul_le_mul hc hl ?_ (by linarith))
  refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
  split_ifs
  · exact div_nonneg (by positivity) (cuts_nonneg u v i j)
  · exact le_rfl

/-- The square norm of the image of any column. -/
theorem upper_sq (hT : ∀ i j, j ≤ i → T i j = 0)
    (hB : ∀ k < n, ∑ i ∈ range (k + 1), ∑ j ∈ Ico (k + 1) n, T i j ^ 2 ≤ B)
    (v : ℕ → ℝ) :
    ∑ i ∈ range n, (∑ j ∈ range n, T i j * v j) ^ 2 ≤
      2 * B * Real.log (1 + n) * ∑ j ∈ range n, v j ^ 2 := by
  set V := ∑ j ∈ range n, v j ^ 2 with hV
  set y : ℕ → ℝ := fun i => ∑ j ∈ range n, T i j * v j with hy
  set U := ∑ i ∈ range n, y i ^ 2 with hU
  have hV0 : 0 ≤ V := sum_nonneg fun _ _ => sq_nonneg _
  have hU0 : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  rcases hV0.eq_or_lt with h0 | hVp
  · have hv (j : ℕ) (hj : j ∈ range n) : v j = 0 := by
      have := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (v k))).mp (hV ▸ h0.symm) j hj
      simpa using this
    have : U = 0 := sum_eq_zero fun i _ => by
      have : y i = 0 := sum_eq_zero fun j hj => by rw [hv j hj, mul_zero]
      rw [this]; simp
    rw [this, ← h0, mul_zero]
  rcases hU0.eq_or_lt with h0 | hUp
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · simp [hV] at hVp
      · exact h
    have hB0 : 0 ≤ B :=
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _).trans (hB 0 hn)
    have : 0 ≤ Real.log (1 + n) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
    rw [← h0]
    positivity
  have hsV := Real.sq_sqrt hV0
  have hsU := Real.sq_sqrt hU0
  have hpV := Real.sqrt_pos.mpr hVp
  have hpU := Real.sqrt_pos.mpr hUp
  have h := unit_form hT hB (fun i => y i / √U) (fun j => v j / √V)
    (by simp only [div_pow, ← sum_div, hsU]; exact (div_self hUp.ne').le)
    (by simp only [div_pow, ← sum_div, hsV]; exact div_self hVp.ne')
  have he : ∑ i ∈ range n, ∑ j ∈ range n, y i / √U * T i j * (v j / √V) = √U / √V := by
    have : ∀ i ∈ range n, ∑ j ∈ range n, y i / √U * T i j * (v j / √V) =
        y i ^ 2 / (√U * √V) := by
      intro i _
      have : ∀ j ∈ range n, y i / √U * T i j * (v j / √V) =
          y i / (√U * √V) * (T i j * v j) := by
        intro j _
        field_simp
      rw [sum_congr rfl this, ← mul_sum]
      change y i / (√U * √V) * y i = _
      ring
    rw [sum_congr rfl this, ← sum_div, ← hU]
    nth_rw 1 [← hsU]
    field_simp
  rw [he, div_pow, hsU, hsV, div_le_iff₀ hVp] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
