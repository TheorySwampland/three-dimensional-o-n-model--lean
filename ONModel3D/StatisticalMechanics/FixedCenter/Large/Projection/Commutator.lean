module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The double commutator with a slowly varying degree cutoff,
center-kernel/projection.md, lines 176–200. Each form has finite band width
and at most quadratic growth. The strong decay of its constants in the band
width is enough to remove the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection

open Filter Finset
open scoped Topology

/-- The cutoff which is one up to `R` and vanishes from `2 * R` on. -/
def cutoff (R k : ℕ) : ℝ := max 0 (min 1 (2 - k / R))

theorem cutoff_nonneg (R k : ℕ) : 0 ≤ cutoff R k := le_max_left _ _

theorem cutoff_le_one (R k : ℕ) : cutoff R k ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem cutoff_eq_one {R k : ℕ} (h : k ≤ R) : cutoff R k = 1 := by
  have hk : (k : ℝ) / R ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.mpr h) (Nat.cast_nonneg R)
  rw [cutoff, min_eq_left (by linarith only [hk]), max_eq_right zero_le_one]

theorem cutoff_eq_zero {R k : ℕ} (hR : 0 < R) (h : 2 * R ≤ k) : cutoff R k = 0 := by
  have hk : 2 ≤ (k : ℝ) / R := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr hR)]
    exact_mod_cast h
  exact max_eq_left ((min_le_right _ _).trans (by linarith only [hk]))

theorem abs_cutoff_sub_le {R k l e : ℕ} (hkl : k ≤ l + e) (hlk : l ≤ k + e) :
    |cutoff R k - cutoff R l| ≤ e / R := by
  have h1 : |cutoff R k - cutoff R l| ≤ |(k : ℝ) / R - l / R| := by
    have hm := abs_max_sub_max_le_max (0 : ℝ) (min 1 (2 - (k : ℝ) / R)) 0 (min 1 (2 - (l : ℝ) / R))
    have hn := abs_min_sub_min_le_max (1 : ℝ) (2 - (k : ℝ) / R) 1 (2 - (l : ℝ) / R)
    rw [sub_self, abs_zero, max_eq_right (a := (0 : ℝ)) (abs_nonneg _)] at hm hn
    refine (hm.trans hn).trans_eq ?_
    rw [show (2 : ℝ) - k / R - (2 - l / R) = -((k : ℝ) / R - l / R) by ring, abs_neg]
  refine h1.trans ?_
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R)]
  refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (Nat.cast_nonneg R)
  · have : (l : ℝ) ≤ k + e := by exact_mod_cast hlk
    linarith only [this]
  · have : (k : ℝ) ≤ l + e := by exact_mod_cast hkl
    linarith only [this]

theorem sum_filter_le_tail {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (hs : Summable f) (m K : ℕ) :
    ∑ k ∈ (range K).filter (fun k => m ≤ k), f k ≤ ∑' k, f (k + m) := by
  have he : (range K).filter (fun k => m ≤ k) = Ico m K := by
    ext k
    simp [and_comm]
  rw [he, sum_Ico_eq_sum_range]
  simp only [add_comm m]
  exact ((summable_nat_add_iff m).mpr hs).sum_le_tsum _ fun k _ => hf _

variable {c a : ℕ → ℝ}

/-- One band of the commutator. The entries vanish more than `e` away from the
diagonal. -/
theorem band_le {B : ℕ → ℕ → ℝ} {R e : ℕ} {γ : ℝ} (hR : 0 < R) (hγ : 0 ≤ γ) (ha : ∀ k, 0 ≤ a k)
    (hs : ∀ k l, B k l = B l k) (hb : ∀ k l, |B k l| ≤ γ * (k * l) * (a k * a l))
    (hz : ∀ k l, l + e < k → B k l = 0) (hsq : Summable fun k => a k ^ 2) :
    |∑ k ∈ range (2 * R), ∑ l ∈ range (2 * R), cutoff R k * cutoff R l * B k l -
      ∑ l ∈ range (2 * R), cutoff R l ^ 2 * ∑ k ∈ range (l + e + 1), B k l| ≤
      8 * (γ * (1 + e) ^ 5) * ∑' k, a (k + (R - e)) ^ 2 := by
  let K := 2 * R + e + 1
  let ζ := cutoff R
  let u (k : ℕ) : ℝ := if R - e ≤ k then a k ^ 2 else 0
  have hK : range (2 * R) ⊆ range K := range_subset_range.mpr (by omega)
  have h0 (k : ℕ) (_ : k ∈ range K) (h : k ∉ range (2 * R)) : ζ k = 0 :=
    cutoff_eq_zero hR (not_lt.mp (mem_range.not.mp h))
  have hq : ∑ k ∈ range (2 * R), ∑ l ∈ range (2 * R), ζ k * ζ l * B k l =
      ∑ k ∈ range K, ∑ l ∈ range K, ζ k * ζ l * B k l := by
    rw [sum_subset hK fun k hk h => by simp [h0 k hk h]]
    exact sum_congr rfl fun k _ => sum_subset hK fun l hl h => by simp [h0 l hl h]
  have hw : ∑ l ∈ range (2 * R), ζ l ^ 2 * ∑ k ∈ range (l + e + 1), B k l =
      ∑ l ∈ range K, ∑ k ∈ range K, ζ l ^ 2 * B k l := by
    rw [← sum_subset hK fun l hl h => by simp [h0 l hl h]]
    refine sum_congr rfl fun l hl => ?_
    rw [← mul_sum]
    congr 1
    refine sum_subset (range_subset_range.mpr ?_) fun k _ h => hz k l ?_
    · have := mem_range.mp hl
      omega
    · have := mem_range.not.mp h
      omega
  have hw' : ∑ l ∈ range K, ∑ k ∈ range K, ζ l ^ 2 * B k l =
      ∑ k ∈ range K, ∑ l ∈ range K, (ζ k ^ 2 + ζ l ^ 2) / 2 * B k l := by
    have h1 : ∑ l ∈ range K, ∑ k ∈ range K, ζ l ^ 2 * B k l =
        ∑ k ∈ range K, ∑ l ∈ range K, ζ k ^ 2 * B k l :=
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hs]
    have h2 : ∑ l ∈ range K, ∑ k ∈ range K, ζ l ^ 2 * B k l =
        ∑ k ∈ range K, ∑ l ∈ range K, ζ l ^ 2 * B k l := sum_comm
    have h3 : ∑ k ∈ range K, ∑ l ∈ range K, (ζ k ^ 2 + ζ l ^ 2) / 2 * B k l =
        (∑ k ∈ range K, ∑ l ∈ range K, ζ k ^ 2 * B k l +
          ∑ k ∈ range K, ∑ l ∈ range K, ζ l ^ 2 * B k l) / 2 := by
      rw [← sum_add_distrib, sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [← sum_add_distrib, sum_div]
      exact sum_congr rfl fun l _ => by ring
    rw [h3, ← h1, ← h2]
    ring
  have hd : ∑ k ∈ range (2 * R), ∑ l ∈ range (2 * R), ζ k * ζ l * B k l -
      ∑ l ∈ range (2 * R), ζ l ^ 2 * ∑ k ∈ range (l + e + 1), B k l =
      ∑ k ∈ range K, ∑ l ∈ range K, -((ζ k - ζ l) ^ 2 / 2 * B k l) := by
    rw [hq, hw, hw', ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun l _ => by ring
  have ht (k l : ℕ) (hk : k ∈ range K) (hl : l ∈ range K) :
      |-((ζ k - ζ l) ^ 2 / 2 * B k l)| ≤
        if k ≤ l + e ∧ l ≤ k + e then γ * (1 + e) ^ 4 * (u k + u l) else 0 := by
    have hu (k : ℕ) : 0 ≤ u k := by
      unfold u
      split_ifs <;> positivity
    split_ifs with h
    · rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      by_cases hm : k ≤ R ∧ l ≤ R
      · rw [show ζ k = 1 from cutoff_eq_one hm.1, show ζ l = 1 from cutoff_eq_one hm.2, sub_self]
        have := mul_nonneg (mul_nonneg hγ (by positivity : (0 : ℝ) ≤ (1 + e) ^ 4))
          (add_nonneg (hu k) (hu l))
        simpa using this
      have hku : u k = a k ^ 2 := ite_eq_left (by omega)
      have hlu : u l = a l ^ 2 := ite_eq_left (by omega)
      have hRr : (0 : ℝ) < R := Nat.cast_pos.mpr hR
      have hkb : (k : ℝ) ≤ 2 * R + e := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hlb : (l : ℝ) ≤ 2 * R + e := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hl)
      have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
      have hkr : (k : ℝ) ≤ R * (2 * (1 + e)) := by nlinarith only [hkb, hR1, Nat.cast_nonneg (α := ℝ) e]
      have hlr : (l : ℝ) ≤ R * (2 * (1 + e)) := by nlinarith only [hlb, hR1, Nat.cast_nonneg (α := ℝ) e]
      have hz2 : (ζ k - ζ l) ^ 2 ≤ (e / R) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_cutoff_sub_le h.1 h.2) 2
      have hkl : (k : ℝ) * l ≤ (R * (2 * (1 + e))) ^ 2 := by
        rw [sq]
        exact mul_le_mul hkr hlr (Nat.cast_nonneg _) (by positivity)
      have haa : a k * a l ≤ (a k ^ 2 + a l ^ 2) / 2 := by
        nlinarith only [sq_nonneg (a k - a l)]
      calc (ζ k - ζ l) ^ 2 / 2 * |B k l|
          ≤ (e / R) ^ 2 / 2 * (γ * (k * l) * (a k * a l)) := by
            exact mul_le_mul (div_le_div_of_nonneg_right hz2 two_pos.le) (hb k l) (abs_nonneg _)
              (by positivity)
        _ ≤ (e / R) ^ 2 / 2 * (γ * (R * (2 * (1 + e))) ^ 2 * ((a k ^ 2 + a l ^ 2) / 2)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hkl hγ) haa
              (mul_nonneg (ha k) (ha l)) (by positivity)) (by positivity)
        _ = γ * ((e : ℝ) ^ 2 * (1 + e) ^ 2) * (a k ^ 2 + a l ^ 2) := by
            field_simp
        _ ≤ γ * (1 + e) ^ 4 * (u k + u l) := by
            rw [hku, hlu]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hγ) (by positivity)
            have : (e : ℝ) ^ 2 ≤ (1 + e) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg e) (by linarith only) 2
            calc (e : ℝ) ^ 2 * (1 + e) ^ 2 ≤ (1 + e) ^ 2 * (1 + e) ^ 2 :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = _ := by ring
    · have hB : B k l = 0 := by
        by_cases hkl : k ≤ l + e
        · rw [hs]
          exact hz l k (by omega)
        · exact hz k l (by omega)
      simp [hB]
  have hu (k : ℕ) : 0 ≤ u k := by
    unfold u
    split_ifs <;> positivity
  have hC : 0 ≤ γ * (1 + e : ℝ) ^ 4 := by positivity
  have hcount (k : ℕ) : ∑ l ∈ range K, (if k ≤ l + e ∧ l ≤ k + e then u k else 0) ≤
      2 * (1 + e) * u k := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hu k)
    have hc : ((range K).filter fun l => k ≤ l + e ∧ l ≤ k + e).card ≤ 2 * (1 + e) := by
      refine (card_le_card (t := Icc (k - e) (k + e)) fun l hl => ?_).trans ?_
      · obtain ⟨-, h1, h2⟩ := mem_filter.mp hl
        exact mem_Icc.mpr ⟨by omega, h2⟩
      · rw [Nat.card_Icc]
        omega
    exact_mod_cast hc
  have hsum : ∑ k ∈ range K, u k ≤ ∑' k, a (k + (R - e)) ^ 2 := by
    rw [← sum_filter]
    exact sum_filter_le_tail (fun k => sq_nonneg _) hsq (R - e) K
  have hhalf : ∑ k ∈ range K, ∑ l ∈ range K, (if k ≤ l + e ∧ l ≤ k + e then u k else 0) ≤
      2 * (1 + e) * ∑' k, a (k + (R - e)) ^ 2 := by
    refine (sum_le_sum fun k _ => hcount k).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hhalf' : ∑ k ∈ range K, ∑ l ∈ range K, (if k ≤ l + e ∧ l ≤ k + e then u l else 0) ≤
      2 * (1 + e) * ∑' k, a (k + (R - e)) ^ 2 := by
    rw [sum_comm]
    simpa only [and_comm] using hhalf
  rw [hd]
  calc |∑ k ∈ range K, ∑ l ∈ range K, -((ζ k - ζ l) ^ 2 / 2 * B k l)|
      ≤ ∑ k ∈ range K, ∑ l ∈ range K,
          (if k ≤ l + e ∧ l ≤ k + e then γ * (1 + e) ^ 4 * (u k + u l) else 0) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l hl => ht k l hk hl))
    _ = γ * (1 + e) ^ 4 *
          (∑ k ∈ range K, ∑ l ∈ range K, (if k ≤ l + e ∧ l ≤ k + e then u k else 0) +
            ∑ k ∈ range K, ∑ l ∈ range K, (if k ≤ l + e ∧ l ≤ k + e then u l else 0)) := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun k _ => ?_
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun l _ => ?_
        split_ifs
        · rfl
        · rw [add_zero, mul_zero]
    _ ≤ γ * (1 + e) ^ 4 * (2 * (1 + e) * ∑' k, a (k + (R - e)) ^ 2 +
          2 * (1 + e) * ∑' k, a (k + (R - e)) ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hhalf hhalf') hC
    _ = 4 * (γ * (1 + e) ^ 5) * ∑' k, a (k + (R - e)) ^ 2 := by ring
    _ ≤ _ := by
        have hT : 0 ≤ ∑' k, a (k + (R - e)) ^ 2 := tsum_nonneg fun k => sq_nonneg _
        have hG : 0 ≤ γ * (1 + e : ℝ) ^ 5 := by positivity
        nlinarith only [mul_nonneg hG hT]

/-- The cut quadratic form tends to zero when all pairings with the retained
components vanish. -/
theorem tendsto_cutoff {B : ℕ → ℕ → ℕ → ℝ} {d : ℕ} (hc : ∀ D, 0 ≤ c D) (ha : ∀ k, 0 ≤ a k)
    (hs : ∀ D k l, B D k l = B D l k)
    (hb : ∀ D k l, |B D k l| ≤ c D * (k * l) * (a k * a l))
    (hz : ∀ D k l, l + D * d < k → B D k l = 0)
    (h0 : ∀ l, HasSum (fun D => ∑ k ∈ range (l + D * d + 1), B D k l) 0)
    (hsq : Summable fun k => a k ^ 2)
    (hcs : Summable fun D => c D * (1 + ((D * d : ℕ) : ℝ)) ^ 5) :
    Tendsto (fun R : ℕ => ∑' D, ∑ k ∈ range (2 * R), ∑ l ∈ range (2 * R),
      cutoff R k * cutoff R l * B D k l) atTop (𝓝 0) := by
  let Q (R D : ℕ) := ∑ k ∈ range (2 * R), ∑ l ∈ range (2 * R), cutoff R k * cutoff R l * B D k l
  let W (R D : ℕ) := ∑ l ∈ range (2 * R), cutoff R l ^ 2 * ∑ k ∈ range (l + D * d + 1), B D k l
  let T (m : ℕ) := ∑' k, a (k + m) ^ 2
  have hW (R : ℕ) : HasSum (W R) 0 := by
    have h := hasSum_sum (s := range (2 * R)) fun l _ => (h0 l).mul_left (cutoff R l ^ 2)
    simpa only [mul_zero, sum_const_zero] using h
  have hE {R : ℕ} (hR : 0 < R) (D : ℕ) : |Q R D - W R D| ≤
      8 * (c D * (1 + ((D * d : ℕ) : ℝ)) ^ 5) * T (R - D * d) :=
    band_le hR (hc D) ha (hs D) (hb D) (hz D) hsq
  have hT0 (m : ℕ) : 0 ≤ T m := tsum_nonneg fun k => sq_nonneg _
  have hT (m : ℕ) : T m ≤ T 0 := by
    have h := hsq.sum_add_tsum_nat_add m
    have hp := sum_nonneg fun k (_ : k ∈ range m) => sq_nonneg (a k)
    have h2 : T 0 = ∑' k, a k ^ 2 := rfl
    rw [h2, ← h]
    exact le_add_of_nonneg_left hp
  have hbound {R : ℕ} (hR : 0 < R) (D : ℕ) : ‖Q R D - W R D‖ ≤
      8 * (c D * (1 + ((D * d : ℕ) : ℝ)) ^ 5) * T 0 :=
    (hE hR D).trans (mul_le_mul_of_nonneg_left (hT _)
      (mul_nonneg (by norm_num) (mul_nonneg (hc D) (by positivity))))
  have hsb : Summable fun D => 8 * (c D * (1 + ((D * d : ℕ) : ℝ)) ^ 5) * T 0 :=
    (hcs.mul_left 8).mul_right _
  have ht : Tendsto (fun R : ℕ => ∑' D, (Q R D - W R D)) atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsb (fun D => ?_)
      ((eventually_gt_atTop 0).mono fun R hR D => hbound hR D)
    have h1 : Tendsto (fun R : ℕ => T (R - D * d)) atTop (𝓝 0) :=
      (tendsto_sum_nat_add fun k => a k ^ 2).comp (tendsto_sub_atTop_nat (D * d))
    have h2 := h1.const_mul (8 * (c D * (1 + ((D * d : ℕ) : ℝ)) ^ 5))
    rw [mul_zero] at h2
    exact squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun R hR => hE hR D) h2
  rw [tsum_zero] at ht
  refine ht.congr' ((eventually_gt_atTop 0).mono fun R hR => ?_)
  have hd : Summable fun D => Q R D - W R D := hsb.of_norm_bounded (hbound hR)
  have h := hd.hasSum.add (hW R)
  simp only [sub_add_cancel, add_zero] at h
  exact h.tsum_eq.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection
end
