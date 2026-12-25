module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Triangle

/-! The defect of the ends of an interval of scales with the logarithm of its
length and of its inverse cost, the second version of
non-gaussianity/summable/triangle.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Finset MeasureTheory
open Duration (Window two)
open Ratio
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ e : ℕ → ℝ}

/-- A gap of logarithmic length for a given regularization. -/
theorem exists_gap {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 → ∃ h : ℕ, C ≤ 2 ^ (h + 2) ∧
      (h + 7 : ℝ) ≤ G * Real.log (2 + n + 1 / ε) ∧
      (n:ℝ) ^ 2 / ε * (((2:ℝ) ^ (h + 2))⁻¹) ^ α ≤ 1 := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  obtain ⟨q, hq⟩ := exists_nat_ge (3 / α)
  refine ⟨2 * (s + 7 + q) + 2 * q, by positivity, fun n ε hε hε1 => ?_⟩
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hi : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
  set y := 2 + (n:ℝ) + 1 / ε with hy
  have hy3 : 3 ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hl2 := Real.log_two_gt_d9
  have hly : 1 / 2 ≤ Real.log y := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ y)
    linarith
  set k := ⌈Real.log y / Real.log 2⌉₊ with hk
  have hk1 : y ≤ 2 ^ k := by
    have h1 : Real.log y ≤ k * Real.log 2 := by
      rw [← div_le_iff₀ (by linarith)]
      exact Nat.le_ceil _
    rw [← Real.log_pow] at h1
    exact (Real.log_le_log_iff hy0 (by positivity)).mp h1
  have hk2 : (k:ℝ) ≤ 2 * Real.log y + 1 := by
    have h1 := (Nat.ceil_lt_add_one (div_nonneg (by linarith : 0 ≤ Real.log y)
      (by linarith : 0 ≤ Real.log 2))).le
    refine h1.trans (add_le_add ?_ le_rfl)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  refine ⟨s + q * k, ?_, ?_, ?_⟩
  · exact hs.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · push_cast
    have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith [mul_le_mul_of_nonneg_left hk2 hq0,
      mul_le_mul_of_nonneg_left hly (by positivity : (0:ℝ) ≤ s + 7 + q)]
  · have hpow : (((2:ℝ) ^ (s + q * k + 2))⁻¹) ^ α ≤ (y ^ 3)⁻¹ := by
      rw [Real.inv_rpow (by positivity)]
      refine inv_anti₀ (by positivity) ?_
      calc y ^ 3 = y ^ (3:ℝ) := by rw [← Real.rpow_natCast]; norm_num
        _ ≤ y ^ ((q:ℝ) * α) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) ((div_le_iff₀ hα).mp hq)
        _ = (y ^ q) ^ α := by rw [Real.rpow_mul hy0.le, Real.rpow_natCast]
        _ ≤ ((2:ℝ) ^ (s + q * k + 2)) ^ α := by
            refine Real.rpow_le_rpow (by positivity) ?_ hα.le
            calc y ^ q ≤ (2 ^ k) ^ q := pow_le_pow_left₀ hy0.le hk1 q
              _ = 2 ^ (q * k) := by rw [← pow_mul, mul_comm]
              _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    calc _ ≤ y ^ 2 * y * (y ^ 3)⁻¹ := by
          rw [div_eq_mul_one_div]
          refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hn0 (by linarith) 2) (by linarith)
            (by positivity) (by positivity)) hpow (by positivity) (by positivity)
      _ = 1 := by field_simp

/-- The bound for any regularization. -/
theorem regular (hr : IsReflectionPositiveState ν.toMeasure) (hp : Positive i j ν)
    (hc : IsCost i j ν μ e) (ht : Transfer i j ν e) (hs : Single i j ν μ) (hh : Hilbert i j ν)
    (hm : Moderate i j ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Window) (a n : ℕ) (ε : ℝ), IsSource p (2 ^ a / 1000) →
      0 < ε → ε ≤ 1 →
      defect i j ν p (wave (a + n) - wave a) (wave (a + n) - wave a) +
          two i j ν p (wave (a + n) - wave a) ^ 2 ≤
        C * Real.log (2 + n + 1 / ε) * (∑ l ∈ Ico a (a + n), μ l + n * ε) := by
  obtain ⟨C, α, hα, hC, hch⟩ := exists_chain hr hp hc ht hs hh hm
  obtain ⟨Cs, hCs, hs⟩ := hs
  obtain ⟨G, hG, hgap⟩ := exists_gap hα C
  refine ⟨6 * G * (C + 1) + 36 * C ^ 2 + 2 * Cs, by positivity, fun p a n ε hS hε hε1 => ?_⟩
  obtain ⟨h, h1, h2, h3⟩ := hgap n ε hε hε1
  have hb := (hch p a n h _ hS hε h1 h3).bound (by omega)
  rw [regular_apply, combine_sum] at hb
  have hsum : ∑ t ∈ range n, μ (a + t) = ∑ l ∈ Ico a (a + n), μ l := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [hsum] at hb
  have hv := (hs p a hS).2 (a + n) (Nat.le_add_right _ _)
  set m := ∑ l ∈ Ico a (a + n), μ l with hmdef
  have hm0 : 0 ≤ m := sum_nonneg fun l _ => (hc.error l).trans (hc.left l)
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hi : 1 ≤ 1 / ε := (one_le_div hε).mpr hε1
  set δ := (n:ℝ) * ε with hδd
  have hδ0 : 0 ≤ δ := by positivity
  have hl1 : Real.log (1 + n) ≤ Real.log (2 + n + 1 / ε) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl : (1:ℝ) / 2 ≤ Real.log (2 + n + 1 / ε) := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : 2 ≤ 2 + (n:ℝ) + 1 / ε)
    linarith [Real.log_two_gt_d9]
  set ℓ := Real.log (2 + n + 1 / ε) with hℓ
  have hdiag : 0 ≤ ε *
      ∑ t ∈ range n, (∑ s ∈ range n, basis s) t * (∑ s ∈ range n, basis s) t :=
    mul_nonneg hε.le (sum_nonneg fun _ _ => mul_self_nonneg _)
  push_cast at hb
  have hs1 : m + δ ≤ 2 * ℓ * (m + δ) := by nlinarith
  have e1 : 2 * (h + 7 : ℝ) * (C * m + δ) ≤ 2 * (G * ℓ) * ((C + 1) * (m + δ)) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    nlinarith
  have e2 : 4 * C ^ 2 * m ≤ 8 * C ^ 2 * (ℓ * (m + δ)) := by nlinarith [sq_nonneg C]
  have e3 : 2 * (2 * C ^ 2) * Real.log (1 + n) * m ≤ 4 * C ^ 2 * (ℓ * (m + δ)) := by
    have : Real.log (1 + n) * m ≤ ℓ * (m + δ) :=
      mul_le_mul hl1 (by linarith) hm0 (by linarith)
    nlinarith [sq_nonneg C]
  have e4 : Cs * m ≤ 2 * Cs * (ℓ * (m + δ)) := by nlinarith
  nlinarith

/-- The choice of the regularization by the cost of the interval. -/
theorem triangle (hr : IsReflectionPositiveState ν.toMeasure) (hp : Positive i j ν)
    (hc : IsCost i j ν μ e) (ht : Transfer i j ν e) (hs : Single i j ν μ) (hh : Hilbert i j ν)
    (hm : Moderate i j ν) (hμ : ∀ l, 0 < μ l) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Window) (a b : ℕ), IsSource p (2 ^ a / 1000) → a < b →
      defect i j ν p (wave b - wave a) (wave b - wave a) + two i j ν p (wave b - wave a) ^ 2 ≤
        C * (∑ l ∈ Ico a b, μ l) *
          Real.log (2 + (b - a : ℕ) + 1 / ∑ l ∈ Ico a b, μ l) := by
  obtain ⟨C, hC, h⟩ := regular hr hp hc ht hs hh hm
  refine ⟨4 * C, by positivity, fun p a b hS hab => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab.le
  rw [Nat.add_sub_cancel_left]
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  set m := ∑ l ∈ Ico a (a + n), μ l
  have hm0 : 0 < m := sum_pos (fun l _ => hμ l) ⟨a, mem_Ico.mpr ⟨le_rfl, hab⟩⟩
  have hε : 0 < min 1 (m / n) := by positivity
  have h0 := h p a n _ hS hε (min_le_left _ _)
  have h1 : n * min 1 (m / n) ≤ m :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)).trans_eq (by field_simp)
  have h2 : 1 / min 1 (m / n) ≤ 1 + n / m := by
    rcases min_cases (1:ℝ) (m / n) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
    · rw [div_one]
      linarith [div_pos (by linarith : (0:ℝ) < n) hm0]
    · rw [one_div_div]
      linarith
  have h3 : Real.log (2 + n + 1 / min 1 (m / n)) ≤ 2 * Real.log (2 + n + 1 / m) := by
    have hq : 0 < 1 / m := by positivity
    have : 2 * Real.log (2 + n + 1 / m) = Real.log ((2 + n + 1 / m) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [this]
    refine Real.log_le_log (by positivity) ?_
    have : (n:ℝ) / m = n * (1 / m) := by ring
    nlinarith [mul_pos (by linarith : (0:ℝ) < n) hq]
  refine h0.trans ?_
  have hl : 0 ≤ Real.log (2 + n + 1 / m) := Real.log_nonneg (by
    have : 0 < 1 / m := by positivity
    linarith)
  calc _ ≤ C * (2 * Real.log (2 + n + 1 / m)) * (2 * m) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h3 hC.le) (by linarith) (by positivity)
          (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
