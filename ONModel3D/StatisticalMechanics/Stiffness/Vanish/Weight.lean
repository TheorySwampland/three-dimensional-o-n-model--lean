module

public import ONModel3D.Definition

/-! A normalized nonnegative weight on the integers from `0` to `2n` whose
overlap with its unit translate is at least `1 - 5/n²`. It is a tent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish

/-- The coordinates of the support of the weight. -/
def line (n : ℕ) : Finset ℤ := Finset.Ico 0 (2 * n + 1)

/-- A tent of height `n` over the interval from `0` to `2n`. -/
def tent (n : ℕ) (t : ℤ) : ℝ := max 0 (min (t : ℝ) (2 * n - t))

theorem tent_nonneg (n : ℕ) (t : ℤ) : 0 ≤ tent n t := le_max_left _ _

theorem tent_eq_zero {n : ℕ} {t : ℤ} (h : t ≤ 0 ∨ 2 * (n : ℤ) ≤ t) : tent n t = 0 := by
  refine max_eq_left (min_le_iff.mpr ?_)
  rcases h with h | h
  · exact .inl (by exact_mod_cast h)
  · exact .inr (sub_nonpos.mpr (by exact_mod_cast h))

theorem abs_tent_sub_le (n : ℕ) (t : ℤ) : |tent n (t + 1) - tent n t| ≤ 1 := by
  have h := abs_max_sub_max_le_max 0 (min ((t + 1 : ℤ) : ℝ) (2 * n - (t + 1 : ℤ))) 0
    (min (t : ℝ) (2 * n - t))
  refine h.trans (max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
  · push_cast
    simp
  · push_cast
    rw [show (2 * (n : ℝ) - (t + 1) - (2 * n - t)) = -1 by ring]
    simp

theorem sum_tent_shift (n : ℕ) :
    ∑ t ∈ line n, tent n (t + 1) ^ 2 = ∑ t ∈ line n, tent n t ^ 2 := by
  have h : ∑ t ∈ line n, tent n (t + 1) ^ 2 =
      ∑ t ∈ Finset.Ico (0 + 1 : ℤ) (2 * n + 1 + 1), tent n t ^ 2 :=
    Finset.sum_Ico_add' (fun t => tent n t ^ 2) 0 (2 * (n : ℤ) + 1) 1
  rw [h]
  have hz {t : ℤ} (h : t ≤ 0 ∨ 2 * (n : ℤ) ≤ t) : tent n t ^ 2 = 0 := by
    rw [tent_eq_zero h, zero_pow two_ne_zero]
  trans ∑ t ∈ Finset.Ico (0 : ℤ) (2 * n + 1 + 1), tent n t ^ 2
  · refine Finset.sum_subset (fun t ht => ?_) fun t ht hn => hz ?_ <;>
      simp only [Finset.mem_Ico] at * <;> omega
  · refine (Finset.sum_subset (fun t ht => ?_) fun t ht hn => hz ?_).symm <;>
      simp only [line, Finset.mem_Ico] at * <;> omega

theorem sum_squares (n : ℕ) : (n : ℝ) ^ 3 / 3 ≤ ∑ t ∈ Finset.range (n + 1), (t : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

theorem sum_tent (n : ℕ) : (n : ℝ) ^ 3 / 3 ≤ ∑ t ∈ line n, tent n t ^ 2 := by
  refine (sum_squares n).trans ?_
  have h : ∑ t ∈ Finset.range (n + 1), (t : ℝ) ^ 2 =
      ∑ t ∈ (Finset.range (n + 1)).map Nat.castEmbedding, tent n t ^ 2 := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun t ht => ?_
    have h : (t : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have h₀ : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    rw [tent, Nat.castEmbedding_apply, Int.cast_natCast, min_eq_left (by linarith),
      max_eq_right h₀]
  rw [h]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => sq_nonneg _
  obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
  have := Finset.mem_range.mp hs
  simp only [line, Finset.mem_Ico, Nat.castEmbedding_apply]
  omega

theorem sum_tent_mul {n : ℕ} (hn : 1 ≤ n) :
    (1 - 5 / (n : ℝ) ^ 2) * ∑ t ∈ line n, tent n t ^ 2 ≤
      ∑ t ∈ line n, tent n t * tent n (t + 1) := by
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : ∑ t ∈ line n, (tent n (t + 1) - tent n t) ^ 2 ≤ 3 * n := by
    refine (Finset.sum_le_card_nsmul _ _ 1 fun t _ =>
      (sq_le_one_iff_abs_le_one _).mpr (abs_tent_sub_le n t)).trans ?_
    have hc : (line n).card = 2 * n + 1 := by
      rw [line, Int.card_Ico]
      omega
    rw [hc, nsmul_eq_mul]
    push_cast
    linarith
  have he : ∑ t ∈ line n, (tent n (t + 1) - tent n t) ^ 2 =
      2 * ∑ t ∈ line n, tent n t ^ 2 - 2 * ∑ t ∈ line n, tent n t * tent n (t + 1) := by
    have h (t : ℤ) : (tent n (t + 1) - tent n t) ^ 2 =
        tent n (t + 1) ^ 2 + tent n t ^ 2 - 2 * (tent n t * tent n (t + 1)) := by ring
    simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_tent_shift]
    ring
  have hq : 3 * (n : ℝ) / 2 ≤ 5 / (n : ℝ) ^ 2 * ∑ t ∈ line n, tent n t ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_tent n) (by positivity))
    have : 5 / (n : ℝ) ^ 2 * ((n : ℝ) ^ 3 / 3) = 5 * n / 3 := by field_simp
    rw [this]
    linarith
  linarith

/-- A one-dimensional weight. -/
theorem exists_line {n : ℕ} (hn : 1 ≤ n) : ∃ b : ℤ → ℝ, (∀ t, 0 ≤ b t) ∧
    (∀ t, t ∉ line n → b t = 0) ∧
    ∑ t ∈ line n, b t ^ 2 = 1 ∧ 1 - 5 / (n : ℝ) ^ 2 ≤ ∑ t ∈ line n, b t * b (t + 1) := by
  have h₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let q := ∑ t ∈ line n, tent n t ^ 2
  have hq : 0 < q := lt_of_lt_of_le (by positivity) (sum_tent n)
  have hs := Real.sq_sqrt hq.le
  refine ⟨fun t => tent n t / √q, fun t => div_nonneg (tent_nonneg n t) (Real.sqrt_nonneg q),
    fun t ht => ?_, ?_, ?_⟩
  · dsimp only
    rw [tent_eq_zero, zero_div]
    simp only [line, Finset.mem_Ico] at ht
    omega
  · simp only [div_pow, hs, ← Finset.sum_div]
    exact div_self hq.ne'
  · simp only [div_mul_div_comm, ← sq, hs, ← Finset.sum_div]
    exact (le_div_iff₀ hq).mpr (sum_tent_mul hn)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Vanish
end
