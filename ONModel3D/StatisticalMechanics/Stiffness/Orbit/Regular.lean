module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Turn
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-! Energies whose second and third variations along a one-parameter group are
bounded. All weighted means up to the third derivative are bounded by one
exponential moment of the first variation, uniformly on compact time intervals,
continuity/orbit-score.md, section 3, (9). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open MeasureTheory

variable {Ω : Type*} [TopologicalSpace Ω] {T : Turn Ω} {E X Y W F G : Ω → ℝ} {C : ℝ}


/-- The first variation `X` of the energy `E` has bounded further variations. -/
structure IsRegular (T : Turn Ω) (E X Y W : Ω → ℝ) (C : ℝ) : Prop where
  first : T.HasSlope E X
  second : T.HasSlope X Y
  third : T.HasSlope Y W
  bound_second : ∀ σ, |Y σ| ≤ C
  bound_third : ∀ σ, |W σ| ≤ C

namespace IsRegular

theorem nonneg [Nonempty Ω] (h : IsRegular T E X Y W C) : 0 ≤ C :=
  (abs_nonneg _).trans (h.bound_second (Classical.arbitrary Ω))

theorem abs_first (h : IsRegular T E X Y W C) (t : ℝ) (σ : Ω) :
    |X (T.move t σ)| ≤ |X σ| + C * |t| := by
  have h1 := h.second.abs_sub_le (t := t) (σ := σ) fun s _ => h.bound_second _
  linarith [abs_sub_abs_le_abs_sub (X (T.move t σ)) (X σ)]

theorem abs_energy (h : IsRegular T E X Y W C) (t : ℝ) (σ : Ω) :
    |E (T.move t σ) - E σ| ≤ (|X σ| + C * |t|) * |t| := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.bound_second σ)
  refine h.first.abs_sub_le fun s hs => (h.abs_first s σ).trans ?_
  gcongr

section Mean

variable [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
/-- An observable of exponential growth in `X`, after a turn and with weight. -/
theorem abs_weight_le (h : IsRegular T E X Y W C) {K k r : ℝ} (hK : 0 ≤ K) (hk : 0 ≤ k)
    (hF : ∀ σ, |F σ| ≤ K * Real.exp (k * |X σ|)) {t : ℝ} (ht : |t| ≤ r) (σ : Ω) :
    |F (T.move t σ) * Real.exp (E (T.move t σ) - E σ)| ≤
      K * Real.exp (C * r * (k + r)) * Real.exp ((k + r) * |X σ|) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.bound_second σ)
  have hr : 0 ≤ r := (abs_nonneg t).trans ht
  have h1 : k * |X (T.move t σ)| ≤ k * (|X σ| + C * r) :=
    mul_le_mul_of_nonneg_left ((h.abs_first t σ).trans (by gcongr)) hk
  have h2 : E (T.move t σ) - E σ ≤ (|X σ| + C * r) * r :=
    (le_abs_self _).trans ((h.abs_energy t σ).trans (by gcongr))
  rw [abs_mul, Real.abs_exp]
  calc _ ≤ K * Real.exp (k * |X (T.move t σ)|) * Real.exp (E (T.move t σ) - E σ) :=
        mul_le_mul_of_nonneg_right (hF _) (Real.exp_nonneg _)
    _ ≤ K * Real.exp (k * (|X σ| + C * r)) * Real.exp ((|X σ| + C * r) * r) := by gcongr
    _ = _ := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

theorem abs_tilt_le (h : IsRegular T E X Y W C) {K k r : ℝ} (hK : 0 ≤ K) (hk : 0 ≤ k)
    (hF : ∀ σ, |F σ| ≤ K * Real.exp (k * |X σ|)) {t : ℝ} (ht : |t| ≤ r) :
    |T.tilt E μ F t| ≤
      K * Real.exp (C * r * (k + r)) * ∫ σ, Real.exp ((k + r) * |X σ|) ∂μ := by
  have hX := h.first.slope
  rw [← integral_const_mul]
  have hi : Integrable (fun σ => K * Real.exp (C * r * (k + r)) * Real.exp ((k + r) * |X σ|)) μ :=
    Turn.integrable_continuous (by fun_prop)
  refine norm_integral_le_of_norm_le (f := fun σ => F (T.move t σ) * Real.exp (E (T.move t σ) - E σ))
    hi (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs]
  exact h.abs_weight_le hK hk hF ht σ

theorem hasDerivAt_zero (h : IsRegular T E X Y W C) (t : ℝ) :
    HasDerivAt (T.tilt E μ fun _ => 1) (T.tilt E μ X t) t := by
  convert Turn.hasDerivAt_tilt (μ := μ) (T.hasSlope_const 1) h.first t using 2
  simp

theorem hasDerivAt_one (h : IsRegular T E X Y W C) (t : ℝ) :
    HasDerivAt (T.tilt E μ X) (T.tilt E μ (fun σ => Y σ + X σ * X σ) t) t :=
  Turn.hasDerivAt_tilt h.second h.first t

theorem hasDerivAt_two (h : IsRegular T E X Y W C) (t : ℝ) :
    HasDerivAt (T.tilt E μ fun σ => Y σ + X σ * X σ)
      (T.tilt E μ (fun σ => W σ + 3 * X σ * Y σ + X σ ^ 3) t) t := by
  convert Turn.hasDerivAt_tilt (μ := μ) (h.third.add (h.second.mul h.second)) h.first t using 2
  funext σ
  ring

theorem abs_le_exp (x : ℝ) : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem growth (h : IsRegular T E X Y W C) (σ : Ω) :
    |(1 : ℝ)| ≤ (4 * C + 1) * Real.exp (3 * |X σ|) ∧
    |X σ| ≤ (4 * C + 1) * Real.exp (3 * |X σ|) ∧
    |Y σ + X σ * X σ| ≤ (4 * C + 1) * Real.exp (3 * |X σ|) ∧
    |W σ + 3 * X σ * Y σ + X σ ^ 3| ≤ (4 * C + 1) * Real.exp (3 * |X σ|) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (h.bound_second σ)
  set x := |X σ| with hx
  have hx0 : 0 ≤ x := abs_nonneg _
  set y := Real.exp x with hy
  have hy1 : 1 ≤ y := Real.one_le_exp hx0
  have hxy : x ≤ y := by simpa [hx, hy] using abs_le_exp (X σ)
  have h3 : Real.exp (3 * x) = y ^ 3 := by rw [hy, ← Real.exp_natCast_mul]; norm_num
  have hy2 : y ≤ y ^ 3 := le_self_pow₀ hy1 (by norm_num)
  have hy3 : 1 ≤ y ^ 3 := one_le_pow₀ hy1
  have hCy : 0 ≤ C * y ^ 3 := by positivity
  have hCy1 : C ≤ C * y ^ 3 := le_mul_of_one_le_right hC hy3
  rw [h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_one]; linarith
  · linarith
  · have h4 : |X σ * X σ| ≤ y ^ 3 := by
      rw [abs_mul, ← hx]
      calc x * x ≤ y * y := by gcongr
        _ = y ^ 2 := (sq y).symm
        _ ≤ y ^ 3 := pow_le_pow_right₀ hy1 (by norm_num)
    linarith [abs_add_le (Y σ) (X σ * X σ), h.bound_second σ]
  · have h4 : |X σ ^ 3| ≤ y ^ 3 := by rw [abs_pow, ← hx]; gcongr
    have h5 : |3 * X σ * Y σ| ≤ 3 * (C * y ^ 3) := by
      rw [abs_mul, abs_mul, ← hx, abs_of_pos (three_pos : (0:ℝ) < 3), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_comm]
      exact mul_le_mul (h.bound_second σ) (hxy.trans hy2) hx0 hC
    linarith [abs_add_three (W σ) (3 * X σ * Y σ) (X σ ^ 3), h.bound_third σ]

omit [CompactSpace Ω] [OpensMeasurableSpace Ω] in
omit [TopologicalSpace Ω] in
/-- Jensen's inequality for an even power. -/
theorem integral_pow_le {n : ℕ} (hn : Even n) (h1 : Integrable F μ)
    (h2 : Integrable (fun σ => F σ ^ n) μ) : (∫ σ, F σ ∂μ) ^ n ≤ ∫ σ, F σ ^ n ∂μ :=
  (hn.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow n).continuousOn isClosed_univ
    (ae_of_all _ fun _ => Set.mem_univ _) h1 h2

end Mean

end IsRegular

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
