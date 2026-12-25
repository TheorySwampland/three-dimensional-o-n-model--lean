module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Instance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The defect of the two ends of an interval of scales is at most one logarithm
of its length times its cost, non-gaussianity/summable/triangle.md, (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio

open Finset MeasureTheory
open Duration (Window two)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {μ e : ℕ → ℝ}

theorem half_le_log (n : ℕ) : (1:ℝ) / 2 ≤ Real.log (2 + n) := by
  have h1 : Real.log 2 ≤ Real.log (2 + n) :=
    Real.log_le_log (by norm_num) (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
  linarith [Real.log_two_gt_d9]

/-- A gap of logarithmic length that absorbs a power of the number of steps. -/
theorem exists_gap {α : ℝ} (hα : 0 < α) (C : ℝ) (M : ℕ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ n : ℕ, ∃ h : ℕ, C ≤ 2 ^ (h + 2) ∧
      (h + 7 : ℝ) ≤ G * Real.log (2 + n) ∧
      (n:ℝ) ^ 2 / ((1 + n : ℝ) ^ (M + 1))⁻¹ * (((2:ℝ) ^ (h + 2))⁻¹) ^ α ≤ 1 := by
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  obtain ⟨q, hq⟩ := exists_nat_ge ((M + 3) / α)
  refine ⟨2 * (s + 7 + q) + 2 * q, by positivity, fun n => ?_⟩
  set k := Nat.clog 2 (2 + n) with hk
  have hk1 : ((2:ℝ) + n) ≤ 2 ^ k := by
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) (2 + n)
  refine ⟨s + q * k, ?_, ?_, ?_⟩
  · exact hs.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have h1 := Nat.pow_pred_clog_lt_self (b := 2) (x := 2 + n) (by omega)
    have h2 : (2:ℝ) ^ (k - 1) ≤ 2 + n := by exact_mod_cast h1.le
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at h3
    have h4 : (k:ℝ) - 1 ≤ ((k - 1 : ℕ) : ℝ) := by
      have : k ≤ (k - 1) + 1 := by omega
      have : (k:ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have h5 : (k:ℝ) - 1 ≤ 2 * Real.log (2 + n) := by
      have := Real.log_two_gt_d9
      nlinarith [(Nat.cast_nonneg (k - 1) : (0:ℝ) ≤ ((k - 1 : ℕ) : ℝ))]
    have h6 := half_le_log n
    push_cast
    have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg q
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith [mul_le_mul_of_nonneg_left h5 hq0,
      mul_le_mul_of_nonneg_left h6 (by positivity : (0:ℝ) ≤ s + 7 + q)]
  · have hn : (0:ℝ) < 2 + n := by positivity
    have hpow : (((2:ℝ) ^ (s + q * k + 2))⁻¹) ^ α ≤ ((2 + n : ℝ) ^ (M + 3))⁻¹ := by
      rw [Real.inv_rpow (by positivity)]
      refine inv_anti₀ (by positivity) ?_
      calc ((2:ℝ) + n) ^ (M + 3) = ((2:ℝ) + n) ^ ((M:ℝ) + 3) := by
            rw [← Real.rpow_natCast]; push_cast; rfl
        _ ≤ ((2:ℝ) + n) ^ ((q:ℝ) * α) := by
            refine Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]) ?_
            exact (div_le_iff₀ hα).mp hq
        _ = (((2:ℝ) + n) ^ q) ^ α := by rw [Real.rpow_mul hn.le, Real.rpow_natCast]
        _ ≤ ((2:ℝ) ^ (s + q * k + 2)) ^ α := by
            refine Real.rpow_le_rpow (by positivity) ?_ hα.le
            calc ((2:ℝ) + n) ^ q ≤ (2 ^ k) ^ q := pow_le_pow_left₀ hn.le hk1 q
              _ = 2 ^ (q * k) := by rw [← pow_mul, mul_comm]
              _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [div_inv_eq_mul]
    calc _ ≤ (n:ℝ) ^ 2 * (1 + n) ^ (M + 1) * ((2 + n : ℝ) ^ (M + 3))⁻¹ :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ (2 + n : ℝ) ^ 2 * (2 + n) ^ (M + 1) * ((2 + n : ℝ) ^ (M + 3))⁻¹ := by
          gcongr <;> linarith
      _ = 1 := by rw [← pow_add, show 2 + (M + 1) = M + 3 by ring]; field_simp

/-- One logarithm for the defect of the ends of an interval. -/
theorem triangle (hr : IsReflectionPositiveState ν.toMeasure) (hp : Positive i j ν)
    (hc : IsCost i j ν μ e) (ht : Transfer i j ν e) (hs : Single i j ν μ) (hh : Hilbert i j ν)
    (hm : Moderate i j ν) (M : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Window) (a b : ℕ), IsSource p (2 ^ a / 1000) → a ≤ b →
      defect i j ν p (wave b - wave a) (wave b - wave a) + two i j ν p (wave b - wave a) ^ 2 ≤
        C * Real.log (2 + (b - a : ℕ)) *
          (∑ l ∈ Ico a b, μ l + ((1 + (b - a : ℕ) : ℝ) ^ M)⁻¹) := by
  obtain ⟨C, α, hα, hC, hch⟩ := exists_chain hr hp hc ht hs hh hm
  obtain ⟨Cs, hCs, hs⟩ := hs
  obtain ⟨G, hG, hgap⟩ := exists_gap hα C M
  refine ⟨6 * G * (C + 1) + 36 * C ^ 2 + 2 * Cs, by positivity, fun p a b hS hab => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [Nat.add_sub_cancel_left]
  obtain ⟨h, h1, h2, h3⟩ := hgap n
  have hδ : 0 < ((1 + n : ℝ) ^ (M + 1))⁻¹ := by positivity
  have hb := (hch p a n h _ hS hδ h1 h3).bound (by omega)
  rw [regular_apply, combine_sum] at hb
  have hsum : ∑ t ∈ range n, μ (a + t) = ∑ l ∈ Ico a (a + n), μ l := by
    rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  rw [hsum] at hb
  have hv := (hs p a hS).2 (a + n) hab
  set m := ∑ l ∈ Ico a (a + n), μ l with hmdef
  have hm0 : 0 ≤ m := sum_nonneg fun l _ => (hc.error l).trans (hc.left l)
  set δ := ((1 + n : ℝ) ^ M)⁻¹ with hδd
  have hδ0 : 0 < δ := by positivity
  have hnε : (n:ℝ) * ((1 + n : ℝ) ^ (M + 1))⁻¹ ≤ δ := by
    rw [hδd, pow_succ, mul_inv, mul_comm, mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_one₀ (by positivity)]
    linarith
  have hl := half_le_log n
  have hl1 : Real.log (1 + n) ≤ Real.log (2 + n) :=
    Real.log_le_log (by positivity) (by linarith)
  set ℓ := Real.log (2 + n) with hℓ
  have hdiag : 0 ≤ ((1 + n : ℝ) ^ (M + 1))⁻¹ *
      ∑ t ∈ range n, (∑ s ∈ range n, basis s) t * (∑ s ∈ range n, basis s) t :=
    mul_nonneg hδ.le (sum_nonneg fun _ _ => mul_self_nonneg _)
  push_cast at hb
  have hs1 : m + δ ≤ 2 * ℓ * (m + δ) := by nlinarith
  have e1 : 2 * (h + 7 : ℝ) * (C * m + n * ((1 + n : ℝ) ^ (M + 1))⁻¹) ≤
      2 * (G * ℓ) * ((C + 1) * (m + δ)) := by
    refine mul_le_mul (by linarith) ?_ (by positivity) (by positivity)
    nlinarith
  have e2 : 4 * C ^ 2 * m ≤ 8 * C ^ 2 * (ℓ * (m + δ)) := by nlinarith [sq_nonneg C]
  have e3 : 2 * (2 * C ^ 2) * Real.log (1 + n) * m ≤ 4 * C ^ 2 * (ℓ * (m + δ)) := by
    have : Real.log (1 + n) * m ≤ ℓ * (m + δ) :=
      mul_le_mul hl1 (by linarith) hm0 (by linarith)
    nlinarith [sq_nonneg C]
  have e4 : Cs * m ≤ 2 * Cs * (ℓ * (m + δ)) := by nlinarith
  nlinarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio
end
