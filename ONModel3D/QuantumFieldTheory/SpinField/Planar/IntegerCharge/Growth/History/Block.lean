module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History.Definition

/-! A dense block forces a unit increase of the monotone function.
Sparse blocks account for at most half the lower frequency in total,
and the incomplete block costs at most one block length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History

open Filter

theorem sum_count (E : Set ℕ) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    count E i j + count E j k = count E i k := by
  classical
  unfold count
  rw [← Finset.Ico_union_Ico_eq_Ico h h', Finset.filter_union, Finset.card_union_of_disjoint]
  exact (Finset.Ico_disjoint_Ico_consecutive i j k).mono
    (Finset.filter_subset ..) (Finset.filter_subset ..)

private theorem count_le (E : Set ℕ) (i j : ℕ) : count E i j ≤ j - i := by
  classical
  exact (Finset.card_filter_le _ (· ∈ E)).trans_eq (Nat.card_Ico i j)

variable {E : Set ℕ} {v : ℕ → ℝ}

private theorem prefix_bound (hm : Monotone v) {γ : ℝ} (hγ : 0 ≤ γ) {L : ℕ} (hL : 0 < L)
    (hp : ∀ i j : ℕ, i + L ≤ j → γ * ((j : ℝ) - i) ≤ (count E i j : ℝ) → v i + 1 ≤ v j)
    (j : ℕ) : (count E 0 j : ℝ) ≤ γ * j + L * (v j - v 0) + L := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hj : L ≤ j
    · let i := j - L
      have hij : i < j := by omega
      have hstep : (count E i j : ℝ) ≤ γ * ((j : ℝ) - i) + L * (v j - v i) := by
        by_cases hd : γ * ((j : ℝ) - i) ≤ (count E i j : ℝ)
        · have hv : 1 ≤ v j - v i := by linarith only [hp i j (by omega) hd]
          have hn : count E i j ≤ L := (count_le E i j).trans (by omega)
          calc
            (count E i j : ℝ) ≤ L := Nat.cast_le.mpr hn
            _ = (L : ℝ) * 1 := (mul_one _).symm
            _ ≤ L * (v j - v i) := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg _)
            _ ≤ _ := le_add_of_nonneg_left
              (mul_nonneg hγ (sub_nonneg.mpr (Nat.cast_le.mpr hij.le)))
        exact (le_of_not_ge hd).trans (le_add_of_nonneg_right
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hm hij.le))))
      rw [← sum_count E (Nat.zero_le i) hij.le, Nat.cast_add]
      exact (add_le_add (ih i hij) hstep).trans_eq (by ring)
    · have hn : count E 0 j ≤ L := (count_le E 0 j).trans (by omega)
      exact (Nat.cast_le.mpr hn).trans (le_add_of_nonneg_left
        (add_nonneg (mul_nonneg hγ (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hm (Nat.zero_le _))))))

theorem gain_of_pays (hm : Monotone v) (he : Frequent E) (hp : Pays E v) : HasGain v := by
  obtain ⟨γ,hγ,hfreq⟩ := he
  obtain ⟨N,hN⟩ := eventually_atTop.mp hfreq
  obtain ⟨L,hL,hstep⟩ := hp (γ/2) (half_pos hγ)
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let δ := γ / 2 / L
  have hd : 0 < δ := div_pos (half_pos hγ) hL'
  refine ⟨δ, 1 + δ*N - v 0, hd, fun j => ?_⟩
  rcases le_total N j with hj | hj
  · have hl := (hN j hj).trans (prefix_bound hm (half_pos hγ).le hL hstep j)
    have hu : δ * j ≤ v j + 1 - v 0 := by
      unfold δ
      rw [div_mul_eq_mul_div, div_le_iff₀ hL']
      linarith only [hl]
    linarith only [hu, mul_nonneg hd.le (Nat.cast_nonneg N : (0:ℝ) ≤ N)]
  · have hu := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj) hd.le
    linarith only [hu, hm (Nat.zero_le j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.History
