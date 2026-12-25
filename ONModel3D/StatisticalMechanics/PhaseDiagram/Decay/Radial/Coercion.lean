module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Slow

/-! The weighted sum of the second moment increments controls the weighted
energy, arrival/radial.md (3), and the unweighted sum of the energy,
summable/laplacian.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Filter
open scoped Topology

variable {G : Site → ℝ} {ρ : ℝ}

namespace Kernel

theorem excess_delay (h : Kernel G) (m : ℕ) (h0 : 1/2 ≤ ρ) (h1 : ρ < 1) (j : ℕ) :
    average ρ (fun i => excess G (i-m)) j ≤ (4^m + 2^m) * average ρ (excess G) j := by
  obtain ⟨C,hC⟩ := h.abs_excess
  have := average_delay (B := 1) h0 h1 (fun i => (h.excess_pos i).le) hC (fun i => by
    rw [excess_small (by norm_num), one_mul]
    have := mul_le_mul_of_nonneg_left (h.excess_lower i) (show (0:ℝ) ≤ 4^i by positivity)
    rwa [mul_inv_cancel₀ (by positivity)] at this) zero_le_one m j
  rwa [one_mul] at this

theorem average_excess_pos (h : Kernel G) (h0 : 0 < ρ) (h1 : ρ < 1) (j : ℕ) :
    0 < average ρ (excess G) j := by
  obtain ⟨C,hC⟩ := h.abs_excess
  exact (mul_pos (pow_pos h0 _) (h.excess_pos j)).trans_le
    (le_average h0.le h1 (fun i => (h.excess_pos i).le) hC j j)

theorem average_increment (h : Kernel G) : ∃ K, 0 ≤ K ∧ ∀ ρ, 0 ≤ ρ → ρ < 1 → ∀ j,
    -(K * average ρ (excess G) j) ≤ average ρ (fun i => moment G (i+1) - moment G i) j := by
  obtain ⟨C,hC⟩ := h.abs_excess
  obtain ⟨K,hK0,hK⟩ := h.moment_bound
  refine ⟨K, hK0, fun ρ h0 h1 j => ?_⟩
  have hs := summable_average h0 h1 hC j
  have hq : ∀ i, |moment G (i+1) - moment G i| ≤ K * C := fun i =>
    (hK i).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC i)) hK0)
  rw [average, average, ← tsum_mul_left, ← tsum_neg]
  refine (hs.mul_left K).neg.tsum_le_tsum (fun i => ?_) (summable_average h0 h1 hq j)
  rw [mul_left_comm, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le_of_abs_le (hK i)) (pow_nonneg h0 _)

end Kernel

/-- arrival/radial.md (3). -/
theorem coercion (h : Kernel G) (hc : Coercive G) : ∃ ρ₀ : ℝ, 1/2 < ρ₀ ∧ ρ₀ < 1 ∧
    ∃ δ > 0, ∃ C, ∀ ρ, ρ₀ < ρ → ρ < 1 → ∀ j,
      δ * average ρ (excess G) j - C * ρ^j ≤
        average ρ (fun i => moment G (i+1) - moment G i) j := by
  by_contra! hneg
  have pick (n : ℕ) := hneg (1 - 1/((n:ℝ)+3))
    (by have : 1/((n:ℝ)+3) ≤ 1/3 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
        linarith)
    (sub_lt_self _ (by positivity)) (1/((n:ℝ)+1)) (by positivity) n
  choose ρ hl h1 j hlt using pick
  have h0 (n : ℕ) : 1/2 ≤ ρ n := by
    have : 1/((n:ℝ)+3) ≤ 1/3 := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith [hl n]
  have hρ (n : ℕ) : 0 < ρ n := by linarith [h0 n]
  obtain ⟨C,hC⟩ := h.abs_excess
  obtain ⟨K,hK0,hK⟩ := h.average_increment
  have hH (n : ℕ) : 0 < average (ρ n) (excess G) (j n) := h.average_excess_pos (hρ n) (h1 n) _
  have hpow (n : ℕ) : n * ρ n ^ j n ≤ (1 + K) * average (ρ n) (excess G) (j n) := by
    have h2 := (hK _ (hρ n).le (h1 n) (j n)).trans_lt (hlt n)
    have h3 : 1/((n:ℝ)+1) * average (ρ n) (excess G) (j n) ≤ average (ρ n) (excess G) (j n) :=
      mul_le_of_le_one_left (hH n).le
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
    linarith
  obtain ⟨δ,hδ,he⟩ := hc (fun n i => ρ n ^ Nat.dist i (j n)) (fun n i => pow_nonneg (hρ n).le _)
    (fun n => summable_near (hρ n).le (h1 n) _) hH (fun m => by
      refine tendsto_ratio hH (fun n => tsum_nonneg fun i =>
        mul_nonneg (abs_nonneg _) (h.excess_pos _).le) (2 * (4^m + 2^m)) fun n => ?_
      have hd := h.excess_delay m (h0 n) (h1 n) (j n)
      have hs := summable_average (hρ n).le (h1 n) (fun i => hC (i-m)) (j n)
      have hi : 0 ≤ (ρ n)⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ (hρ n)).mpr (h1 n).le)
      have hb (i : ℕ) : |ρ n ^ Nat.dist (i+1) (j n) - ρ n ^ Nat.dist i (j n)| *
          excess G (i-m) ≤ ((ρ n)⁻¹ - 1) * (ρ n ^ Nat.dist i (j n) * excess G (i-m)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_near_step (hρ n) (h1 n) i _) (h.excess_pos _).le
      have h2 := ((hs.mul_left _).of_nonneg_of_le (fun i =>
        mul_nonneg (abs_nonneg _) (h.excess_pos _).le) hb).tsum_le_tsum hb (hs.mul_left _)
      rw [tsum_mul_left] at h2
      have h3 := rate_le (h0 n) (h1 n) (hl n)
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      calc _ ≤ (n:ℝ) * (((ρ n)⁻¹ - 1) * average (ρ n) (fun i => excess G (i-m)) (j n)) :=
            mul_le_mul_of_nonneg_left h2 hn
        _ = ((n:ℝ) * ((ρ n)⁻¹ - 1)) * average (ρ n) (fun i => excess G (i-m)) (j n) := by ring
        _ ≤ 2 * average (ρ n) (fun i => excess G (i-m)) (j n) := mul_le_mul_of_nonneg_right h3
            (average_nonneg (hρ n).le (fun i => (h.excess_pos _).le) _)
        _ ≤ 2 * ((4^m + 2^m) * average (ρ n) (excess G) (j n)) := by gcongr
        _ = _ := by rw [average]; ring) (by
      refine tendsto_ratio hH (fun n => tsum_nonneg fun i =>
        div_nonneg (pow_nonneg (hρ n).le _) (by positivity)) (2 * (1 + K)) fun n => ?_
      have := mul_le_mul_of_nonneg_left (near_quarter (h0 n) (h1 n) (j n))
        (Nat.cast_nonneg (α := ℝ) n)
      have h2 : (n:ℝ) * ρ n ^ j n ≤
        (1 + K) * ∑' i, ρ n ^ Nat.dist i (j n) * excess G i := hpow n
      rw [mul_assoc]
      linarith)
  obtain ⟨n,hn,hn'⟩ := (he.and ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds hδ))).exists
  have h2 := hlt n
  have h3 : δ * average (ρ n) (excess G) (j n) ≤
    average (ρ n) (fun i => moment G (i+1) - moment G i) (j n) := hn
  have h4 := mul_lt_mul_of_pos_right hn' (hH n)
  have h5 : 0 ≤ (n:ℝ) * ρ n ^ j n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (hρ n).le _)
  linarith

/-- summable/laplacian.md (1), from the sharp truncations. -/
theorem summable_excess (h : Kernel G) (hc : Coercive G) (hm : ∃ C, ∀ j, |moment G j| ≤ C) :
    Summable (excess G) := by
  by_contra hs
  obtain ⟨C,hC⟩ := h.abs_excess
  obtain ⟨B,hB⟩ := hm
  have hsum (n : ℕ) (g : ℕ → ℝ) : ∑' i, (if i ≤ n then (1:ℝ) else 0) * g i =
      ∑ i ∈ Finset.range (n+1), g i := by
    rw [tsum_eq_sum (s := Finset.range (n+1))]
    · exact Finset.sum_congr rfl fun i hi => by
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), one_mul]
    · intro i hi
      rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hi), zero_mul]
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range (n+1), excess G i) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun i => (h.excess_pos i).le).mp hs).comp
      (tendsto_add_atTop_nat 1)
  have hpos (n : ℕ) : 0 < ∑ i ∈ Finset.range (n+1), excess G i :=
    Finset.sum_pos (fun i _ => h.excess_pos i) ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
  have hz (B : ℝ) {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (hB : ∀ n, u n ≤ B) :
      Tendsto (fun n => u n / ∑ i ∈ Finset.range (n+1), excess G i) atTop (𝓝 0) :=
    squeeze_zero (fun n => div_nonneg (hu n) (hpos n).le)
      (fun n => div_le_div_of_nonneg_right (hB n) (hpos n).le) (tendsto_const_nhds.div_atTop ht)
  obtain ⟨δ,hδ,he⟩ := hc (fun n i => if i ≤ n then 1 else 0)
    (fun n i => by split_ifs <;> norm_num)
    (fun n => summable_of_ne_finset_zero (s := Finset.range (n+1)) fun i hi => by
      rw [ite_eq_right (by simpa [Nat.lt_succ_iff] using hi)])
    (fun n => by rw [hsum]; exact hpos n) (fun m => by
      simp only [hsum]
      refine hz C (fun n => tsum_nonneg fun i => mul_nonneg (abs_nonneg _) (h.excess_pos _).le)
        fun n => ?_
      rw [tsum_eq_single n]
      · simpa using (le_abs_self _).trans (hC (n-m))
      · intro i hi
        obtain h2 | h2 := lt_or_gt_of_ne hi
        · rw [ite_eq_left (Nat.succ_le_of_lt h2), ite_eq_left h2.le, sub_self, abs_zero, zero_mul]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self, abs_zero, zero_mul]) (by
      simp only [div_eq_mul_inv, hsum]
      simp only [← div_eq_mul_inv]
      refine hz 2 (fun n => Finset.sum_nonneg fun i _ => by positivity) fun n => ?_
      have h2 : Summable fun i : ℕ => (1/2:ℝ)^i := summable_geometric_two
      refine (Finset.sum_le_sum fun i _ => ?_).trans
        ((h2.sum_le_tsum (Finset.range (n+1)) fun i _ => by positivity).trans_eq
          tsum_geometric_two)
      rw [one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) i))
  obtain ⟨n,hn,hn'⟩ := (he.and (ht.eventually_gt_atTop (2*B/δ))).exists
  rw [hsum, hsum, Finset.sum_range_sub] at hn
  rw [div_lt_iff₀ hδ] at hn'
  have h2 := abs_le.mp (hB (n+1))
  have h3 := abs_le.mp (hB 0)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
