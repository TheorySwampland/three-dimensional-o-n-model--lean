module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Box

/-! Interpolate long-window powers directly on the lattice. For a fixed
multiplier, increasing the inner radius by one can raise the ratio by
only a bounded factor. This bound is independent of the multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law

open Critical MeasureTheory NonGaussian Orbit Filter

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

private theorem crossing {Y : ℕ → ℝ} {C X : ℝ} (hc : 1 ≤ C)
    (hy : ∀ n, 0 ≤ Y n) (hs : ∀ n, 1 ≤ n → Y (n + 1) ≤ C * Y n)
    (hl : ∃ᶠ n in atTop, Y n ≤ C * X) (hu : ∃ᶠ n in atTop, X ≤ C * Y n) :
    ∃ᶠ n in atTop, X ≤ C * Y n ∧ Y n ≤ C * X := by
  refine frequently_atTop.mpr fun b => ?_
  obtain ⟨n, hn, h₀⟩ := frequently_atTop.mp hl (max b 1)
  obtain ⟨m, hm, h₁⟩ := frequently_atTop.mp hu n
  by_contra h
  have hlow (j : ℕ) (hj : n ≤ j) : Y j ≤ C * X := by
    induction j, hj using Nat.le_induction with
    | base => exact h₀
    | succ j hj ih =>
      have hh : C * Y j < X := lt_of_not_ge fun h' =>
        h ⟨j, (le_max_left _ _).trans (hn.trans hj), h', ih⟩
      have hj' : 1 ≤ j := (le_max_right _ _).trans (hn.trans hj)
      exact (hs j hj').trans (mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_left (hy j) hc).trans hh.le) (zero_le_one.trans hc))
  exact h ⟨m, (le_max_left _ _).trans (hn.trans hm), h₁, hlow m hm⟩

private theorem ratio_step (hν : IsFreeBoundaryState betaChi ν) {k n : ℕ}
    (hk : 0 < k) (hn : 1 ≤ n) :
    boxSum ν (k * (n + 1)) / boxSum ν (n + 1) ≤
      slidingConstant * 4 * (boxSum ν (k * n) / boxSum ν n) := by
  have hp := Nat.mul_pos hk (show 0 < n from hn)
  have hkn : k * n ≤ k * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have hd := Record.Axis.quadratic hν hp hkn
  have hv : (k * (n + 1) : ℕ) ≤ 2 * (k * n) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have hr : (↑(k * (n + 1) : ℕ) : ℝ) / ↑(k * n : ℕ) ≤ 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hp)).mpr (by exact_mod_cast hv)
  have hb : boxSum ν (k * (n + 1)) / boxSum ν (k * n) ≤ slidingConstant * 4 :=
    hd.trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hr 2).trans (by norm_num)) slidingConstant_pos.le)
  rw [← mul_div_assoc]
  have hbound := (div_le_iff₀ (Threshold.boxSum_pos hν _)).mp hb
  exact div_le_div₀ ((Threshold.boxSum_pos hν _).le.trans hbound) hbound
    (Threshold.boxSum_pos hν _) (Threshold.boxSum_mono hν (Nat.le_succ _))

/-- All exponents between two fixed readings are realized, with one
uniform factor, at arbitrarily late integer radii for each multiplier. -/
theorem intermediate_box_sample (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p),
      ∀ η ∈ fixed (clusterLaws ν S p) (timeAct p), ∀ d : ℝ,
        3 - 2 * dimension p μ ≤ d → d ≤ 3 - 2 * dimension p η →
        ∀ k : ℕ, 0 < k → ∃ᶠ n : ℕ in atTop,
          (k : ℝ) ^ d ≤ C * (boxSum ν (k * n) / boxSum ν n) ∧
          boxSum ν (k * n) / boxSum ν n ≤ C * (k : ℝ) ^ d := by
  obtain ⟨c, hc, h⟩ := fixed_box_sample hν hS hp
  let C := max c (max 1 (slidingConstant * 4))
  have h₁ : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : slidingConstant * 4 ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have h₃ : c ≤ C := le_max_left _ _
  refine ⟨C, h₁, fun μ hμ η hη d hd he k hk => ?_⟩
  have hy (n : ℕ) : 0 ≤ boxSum ν (k * n) / boxSum ν n :=
    (div_pos (Threshold.boxSum_pos hν _) (Threshold.boxSum_pos hν _)).le
  have hk' : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  apply crossing h₁ hy fun n hn =>
    (ratio_step hν hk hn).trans (mul_le_mul_of_nonneg_right h₂ (hy n))
  · exact (h μ hμ k hk).mono fun _ hn => hn.2.trans
      (mul_le_mul h₃ (Real.rpow_le_rpow_of_exponent_le hk' hd) (by positivity) (hc.le.trans h₃))
  · exact (h η hη k hk).mono fun n hn =>
      (Real.rpow_le_rpow_of_exponent_le hk' he).trans
        (hn.1.trans (mul_le_mul_of_nonneg_right h₃ (hy n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law
