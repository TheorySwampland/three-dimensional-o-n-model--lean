module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Bulk
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Rest.Reduce
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Exist
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Lattice facts for reconnect/backward.md: the sum of a power of the inverse distance with
an exponent below three, over the inner sites, and the response of an outer window at all
inner sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open Filter MeasureTheory Finset
open Duration (unit two Window)
open Combine (IsShell)
open Tensor (point)
open Threshold (BoundaryState)

/-- The number of sites near a given one. -/
theorem card_near (S : Finset Site) (y : Site) {r : ℕ} (hr : 1 ≤ r) :
    ((S.filter fun x => ‖x - y‖ ≤ (r : ℝ)).card : ℝ) ≤ 27 * (r : ℝ) ^ 3 := by
  have h1 : (S.filter fun x => ‖x - y‖ ≤ (r : ℝ)).card ≤ (box r).card := by
    refine card_le_card_of_injOn (fun x => x - y) (fun x hx => ?_) (sub_left_injective.injOn)
    have h2 := (mem_filter.mp hx).2
    rw [pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)] at h2
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr (abs_le.mp ?_)
    have h3 := h2 k
    rw [Int.norm_eq_abs, ← Int.cast_abs] at h3
    exact_mod_cast h3
  rw [Product.card_box] at h1
  have h4 : ((2 * r + 1) ^ 3 : ℕ) ≤ 27 * r ^ 3 := by
    calc (2 * r + 1) ^ 3 ≤ (3 * r) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = _ := by ring
  exact_mod_cast h1.trans h4

theorem ratio_nonneg (R : ℕ) (x y : Site) : 0 ≤ ratio R x y := by
  rw [ratio]
  positivity

/-- The power of the ratio is paid by the dyadic distances. -/
theorem ratio_le {α : ℝ} (hα : 0 ≤ α) (m : ℕ) (x y : Site) : ratio (2 ^ m) x y ^ α ≤
    1 + ∑ t ∈ range (m + 1), if ‖x - y‖ ≤ ((2 ^ t : ℕ) : ℝ) then
      (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ (m - t) else 0 := by
  have hp : (0 : ℝ) < 2 ^ α := by positivity
  have hn (t : ℕ) (_ : t ∈ range (m + 1)) : (0 : ℝ) ≤ if ‖x - y‖ ≤ ((2 ^ t : ℕ) : ℝ) then
      (2 : ℝ) ^ α * ((2 : ℝ) ^ α) ^ (m - t) else 0 := ite_nonneg (by positivity) le_rfl
  have hR : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  rcases le_or_gt ‖x - y‖ ((2 ^ m : ℕ) : ℝ) with h | h
  · have hex : ∃ t, ‖x - y‖ ≤ ((2 ^ t : ℕ) : ℝ) := ⟨m, h⟩
    classical
    let t := Nat.find hex
    have ht : ‖x - y‖ ≤ ((2 ^ t : ℕ) : ℝ) := Nat.find_spec hex
    have htm : t ≤ m := Nat.find_min' hex h
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ (single_le_sum hn (mem_range.mpr (Nat.lt_succ_of_le htm)))
    rw [ite_eq_left ht]
    have h1 : ratio (2 ^ m) x y ≤ 2 * 2 ^ (m - t) := by
      rw [ratio, min_eq_left h, div_le_iff₀ (by positivity)]
      have h2 : ((2 ^ m : ℕ) : ℝ) = 2 ^ (m - t) * 2 ^ t := by
        rw [← pow_add, Nat.sub_add_cancel htm]
        push_cast
        rfl
      have h3 : (2 : ℝ) ^ t ≤ 2 * max 1 ‖x - y‖ := by
        rcases Nat.eq_zero_or_pos t with h0 | h0
        · rw [h0, pow_zero]
          linarith [le_max_left (1 : ℝ) ‖x - y‖]
        · have h4 := Nat.find_min hex (Nat.sub_lt h0 one_pos)
          rw [not_le] at h4
          obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' h0
          rw [show Nat.find hex - 1 = r by change t - 1 = r; omega] at h4
          push_cast at h4
          rw [hr, pow_succ]
          linarith [le_max_right (1 : ℝ) ‖x - y‖]
      rw [h2]
      calc (2 : ℝ) ^ (m - t) * 2 ^ t ≤ 2 ^ (m - t) * (2 * max 1 ‖x - y‖) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = _ := by ring
    refine (Real.rpow_le_rpow (ratio_nonneg _ _ _) h1 hα).trans_eq ?_
    rw [Real.mul_rpow two_pos.le (by positivity), ← Real.rpow_natCast 2 (m - t), ← Real.rpow_mul
      two_pos.le, mul_comm ((m - t : ℕ) : ℝ), Real.rpow_mul two_pos.le, Real.rpow_natCast]
  · have h1 : ratio (2 ^ m) x y = 1 := by
      rw [ratio, min_eq_right h.le, max_eq_right (by exact_mod_cast Nat.one_le_two_pow),
        div_self hR.ne']
    rw [h1, Real.one_rpow]
    exact le_add_of_nonneg_right (sum_nonneg hn)

/-- The sum over the inner sites. -/
theorem ratio_sum {α : ℝ} (hα : 0 ≤ α) (h3 : α < 3) : ∃ H : ℝ, 0 ≤ H ∧ ∀ (m : ℕ) (y : Site)
    (S : Finset Site), ∑ x ∈ S, ratio (2 ^ m) x y ^ α ≤ S.card + H * ((2 ^ m : ℕ) : ℝ) ^ 3 := by
  let p : ℝ := 2 ^ α
  have hp : 0 < p := by positivity
  have hq : p / 8 < 1 := by
    rw [div_lt_one (by norm_num)]
    calc p < 2 ^ (3 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h3
      _ = 8 := by norm_num
  have hq0 : 0 ≤ p / 8 := by positivity
  refine ⟨27 * p * (1 - p / 8)⁻¹, by
    have := inv_nonneg.mpr (sub_nonneg.mpr hq.le)
    positivity, fun m y S => ?_⟩
  calc _ ≤ ∑ x ∈ S, (1 + ∑ t ∈ range (m + 1), if ‖x - y‖ ≤ ((2 ^ t : ℕ) : ℝ) then
        p * p ^ (m - t) else 0) := sum_le_sum fun x _ => ratio_le hα m x y
    _ = S.card + ∑ t ∈ range (m + 1),
        ((S.filter fun x => ‖x - y‖ ≤ ((2 ^ t : ℕ) : ℝ)).card : ℝ) * (p * p ^ (m - t)) := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, sum_comm]
      congr 1
      exact sum_congr rfl fun t _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ S.card + ∑ t ∈ range (m + 1), 27 * p * ((2 ^ m : ℕ) : ℝ) ^ 3 * (p / 8) ^ (m - t) := by
      refine add_le_add_right (sum_le_sum fun t ht => ?_) _
      refine (mul_le_mul_of_nonneg_right (card_near S y Nat.one_le_two_pow)
        (by positivity)).trans_eq ?_
      have htm : t ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ht)
      have h1 : (((2 ^ m : ℕ) : ℝ)) ^ 3 = 8 ^ (m - t) * ((2 ^ t : ℕ) : ℝ) ^ 3 := by
        push_cast
        rw [← pow_mul, ← pow_mul, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]
        congr 1
        omega
      rw [h1, div_pow]
      field_simp
    _ = S.card + 27 * p * ((2 ^ m : ℕ) : ℝ) ^ 3 * ∑ t ∈ range (m + 1), (p / 8) ^ t := by
      rw [← mul_sum, ← sum_range_reflect (fun t => (p / 8) ^ t)]
      simp only [Nat.add_sub_cancel]
    _ ≤ S.card + 27 * p * ((2 ^ m : ℕ) : ℝ) ^ 3 * (1 - p / 8)⁻¹ := by
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
      rw [← tsum_geometric_of_lt_one hq0 hq]
      exact (summable_geometric_of_lt_one hq0 hq).sum_le_tsum _ fun t _ => pow_nonneg hq0 t
    _ = _ := by ring

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- An outer window has almost the response one at all inner sites. -/
theorem response_close (h : BoundaryState β ν) (hij : i ≠ j) (hn : Ratio.Far.Newtonian i j ν)
    {a : ℝ} (b C : ℝ) (ha : 0 < a) (B : ℝ) {η : ℝ} (hη : 0 < η) : ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M,
      ∀ w, IsShell i j ν a b C (2 ^ n) w → ∀ y, ‖point (2 ^ m) y‖ ≤ B →
        |two i j ν (unit y) w - 1| ≤ η ∧ ‖point (2 ^ n) y‖ ≤ η := by
  obtain ⟨δ₀, hδ₀, hs⟩ := Far.charge_shift hn (Growth.axial_pos h hij) (b := b) ha hη
  let δ := min δ₀ η
  have hδ : 0 < δ := lt_min hδ₀ hη
  obtain ⟨R₀, hR⟩ := eventually_atTop.mp hs
  obtain ⟨M, hM⟩ := exists_nat_gt (B / δ)
  have hM' : B / δ < 2 ^ M := hM.trans (by exact_mod_cast Nat.lt_two_pow_self)
  refine ⟨M, R₀, fun m hm n hn w hw y hy => ?_⟩
  have hRn : R₀ ≤ 2 ^ n := hm.trans ((by omega : m ≤ n).trans Nat.lt_two_pow_self.le)
  have hyn : ‖point (2 ^ n) y‖ ≤ δ := by
    have he : point (2 ^ n) y = ((2 : ℝ) ^ (n - m))⁻¹ • point (2 ^ m) y := by
      ext k
      have : ((2 ^ n : ℕ) : ℝ) = 2 ^ (n - m) * ((2 ^ m : ℕ) : ℝ) := by
        push_cast
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      simp only [point, PiLp.smul_apply, smul_eq_mul, this]
      field_simp
    rw [he, norm_smul, norm_inv, norm_pow, Real.norm_ofNat, inv_mul_le_iff₀ (by positivity)]
    refine hy.trans ?_
    rw [div_lt_iff₀ hδ] at hM'
    exact hM'.le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (by omega)) hδ.le)
  exact ⟨Far.shell_response h.stationary hw (hyn.trans (min_le_left _ _)) fun x y hx => hR _ hRn x y hx,
    hyn.trans (min_le_right _ _)⟩

/-- The response of an outer window at the inner sites is at most two. -/
theorem response_le (h : BoundaryState β ν) (hij : i ≠ j) (hn : Ratio.Far.Newtonian i j ν)
    {a b C : ℝ} (ha : 0 < a) : ∃ M n₀ : ℕ, ∀ m ≥ n₀, ∀ n ≥ m + M,
      ∀ w, IsShell i j ν a b C (2 ^ n) w → ∀ y, ‖point (2 ^ m) y‖ ≤ b → two i j ν (unit y) w ≤ 2 := by
  obtain ⟨M, n₀, hr⟩ := response_close h hij hn b C ha b one_pos
  exact ⟨M, n₀, fun m hm n hn w hw y hy => by
    linarith [(abs_le.mp (hr m hm n hn w hw y hy).1).2]⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
