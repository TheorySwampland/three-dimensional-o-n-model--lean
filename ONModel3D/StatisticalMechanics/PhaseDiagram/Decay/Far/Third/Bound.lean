module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Third.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Result

/-! The third moment of the weighted double label under the parts of a far Laplace window,
arrival/remote.md (3), in the units of the relative size of the second charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far

open Finset MeasureTheory
open Duration (Window window)
open Ratio (relative wave relative_pos)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

theorem far_zero_left (w : Window) (σ : SpinConfiguration N) : far i j 0 w σ = 0 := by
  simp [far, window]

theorem far_zero_right (w : Window) (σ : SpinConfiguration N) : far i j w 0 σ = 0 := by
  simp [far, window]

theorem half_remote {s : Bool} {n : ℕ} (hn : 4 ≤ n) (h0 : half s n ≠ 0) :
    IsRemote (1 / 2) 8 (2 ^ n) (half s n) where
  nonneg := half_nonneg s n
  nonzero := h0
  support _ h := half_shell hn h

theorem double_relative (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (m : ℕ) :
    double i j ν (2 ^ m) = √2 * axial i j ν (2 ^ m) * relative i j ν m := by
  have h1 := Growth.axial_pos h hij (2 ^ m)
  have h2 := Real.sqrt_pos.mpr (zero_lt_two (α := ℝ))
  rw [relative]; field_simp

theorem third_moment (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Combine.Quadratic ν) : ∃ K : ℝ, 0 < K ∧ ∃ M m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ n, m + M ≤ n →
      ∀ (s s' : Bool) (v : Site → ℝ) (V : ℝ), (∀ x, 0 ≤ v x ∧ v x ≤ V / (2:ℝ) ^ (3 * m)) →
        ∫ σ, twin i j (box (2 ^ m)) v σ ^ 3 * far i j (half s n) (half s' n) σ ∂ν.toMeasure ≤
          K * V ^ 3 * relative i j ν m ^ 3 / 4 ^ m := by
  obtain ⟨A, B, C, R₀, p⟩ := exists_profile hN h hij hq
  obtain ⟨K, hK, hc⟩ := cubic_le (a := 1 / 2) (b := 8) h hij p (by norm_num)
  obtain ⟨T, hT, ht⟩ := half_total
  obtain ⟨-, hB, -⟩ := p.pos
  refine ⟨3 / 8 * (K * (√2 * B) ^ 3 * T ^ 2), by positivity, 10, R₀, fun m hm n hn s s' v V hv => ?_⟩
  have hV : 0 ≤ V := by
    have h1 := (hv 0).1.trans (hv 0).2
    by_contra hV
    exact absurd h1 (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp hV) (by positivity)))
  have hu := (relative_pos h hij m).le
  have hr : 0 ≤ 3 / 8 * (K * (√2 * B) ^ 3 * T ^ 2) * V ^ 3 * relative i j ν m ^ 3 / 4 ^ m := by
    positivity
  by_cases hs : half s n = 0
  · simpa [hs, far_zero_left] using hr
  by_cases hs' : half s' n = 0
  · simpa [hs', far_zero_right] using hr
  have hR : (512:ℝ) * ((2 ^ m : ℕ) : ℝ) ≤ 1 / 2 * ((2 ^ n : ℕ) : ℝ) := by
    push_cast
    have : (2:ℝ) ^ (m + 10) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    rw [pow_add] at this; linarith
  have h1 := hc (2 ^ m) (2 ^ n) (by positivity) (hm.trans Nat.lt_two_pow_self.le)
    Nat.one_le_two_pow hR (half s n) (half s' n) (half_remote (by omega) hs)
    (half_remote (by omega) hs') v V fun x => by
      have := hv x; rw [pow_mul'] at this; push_cast; exact this
  rw [third_eq h hij]
  have h2 := (p.upper (2 ^ m) Nat.one_le_two_pow)
  have h3 : double i j ν (2 ^ m) ≤ √2 * B * relative i j ν m / 2 ^ m := by
    rw [double_relative h hij]
    calc _ ≤ √2 * (B / ((2 ^ m : ℕ) : ℝ)) * relative i j ν m := by gcongr
      _ = _ := by push_cast; ring
  have h4 : double i j ν (2 ^ m) ^ 3 ≤ (√2 * B * relative i j ν m / 2 ^ m) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 3
  have h5 : total (half s n) * total (half s' n) ≤ (T * 2 ^ n) * (T * 2 ^ n) :=
    mul_le_mul (ht s n) (ht s' n) (half_remote (by omega) hs').total_pos.le (by positivity)
  have h6 := h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h4 (by positivity)) h5
    (mul_pos (half_remote (by omega) hs).total_pos (half_remote (by omega) hs').total_pos).le
    (by positivity))
  refine (mul_le_mul_of_nonneg_left h6 (by norm_num)).trans (le_of_eq ?_)
  have e4 : (4:ℝ) ^ m = 2 ^ m * 2 ^ m := by rw [← mul_pow]; norm_num
  rw [e4]; push_cast; field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far
end
