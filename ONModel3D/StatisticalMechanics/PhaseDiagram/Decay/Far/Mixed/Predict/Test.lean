module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed.Predict.Box

/-! The bounded observable used in the two-strand comparison. It is supported
inside the core box, and its difference is bounded at the scale of the box by
the truncated real part of the replacement error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed

open Filter Finset MeasureTheory
open Duration (Window window windowed continuous_window)
open Threshold (BoundaryState)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
open Constant (gap2 hard soft continuous_hard continuous_soft hard_local soft_local)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {Q m w : ℕ} {u s t : ℝ} {U W : Window}

theorem window_rotate (hij : i ≠ j) (W : Window) (θ : ℝ) (σ : SpinConfiguration N) :
    window i j W (turn hij θ σ) = Complex.exp (↑(-θ) * Complex.I) * window i j W σ := by
  simp only [window, Finsupp.sum, coord_turn hij, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem window_charge (hij : i ≠ j) (W : Window) :
    ChargeTwo hij (fun σ => window i j W σ ^ 2) := by
  intro θ σ
  simp only [window_rotate hij, mul_pow]

theorem gap_charge (hij : i ≠ j) (m w : ℕ) (u t : ℝ) :
    ChargeTwo hij (gap i j m w u t) := by
  intro θ σ
  simp only [gap, gap2, coord_turn hij, window_rotate hij, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem gap_continuous (i j : Fin N) (m w : ℕ) (u t : ℝ) : Continuous (gap i j m w u t) :=
  continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_const.mul
    ((((Growth.continuous_site i j x).pow 2).div_const _).sub ((continuous_window i j _).pow 2)))

theorem gap_local (hQ : 1 ≤ Q) (w : ℕ) (u t : ℝ) {σ τ : SpinConfiguration N}
    (he : Set.EqOn σ τ (box (2 ^ (m + Q)) : Set Site)) :
    gap i j m w u t σ = gap i j m w u t τ := by
  have h1 : Set.EqOn σ τ (box (2 ^ (m + 1)) : Set Site) :=
    he.mono (coe_subset.mpr (Ratio.box_mono (Nat.pow_le_pow_right two_pos (by omega))))
  unfold gap
  congr 1
  refine sum_congr rfl fun x hx => ?_
  rw [h1 (Ratio.box_mono (Nat.pow_le_pow_right two_pos (Nat.le_succ m)) hx),
    Ratio.window_local (Constant.leaf m w x) (A := (box (2 ^ (m + 1)) : Set Site))
      (coe_subset.mpr (Constant.leaf_source hx).support) h1]

theorem cosine_change {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    |cosine a x - cosine a y| ≤ 4 / a ^ 2 * min 1 |a * (x - y)| := by
  have h1 : |Real.cos (a * y) - Real.cos (a * x)| ≤ 2 * min 1 |a * (x - y)| := by
    have h2 := (abs_sub _ _).trans (add_le_add (Real.abs_cos_le_one (a * y))
      (Real.abs_cos_le_one (a * x)))
    have h3 := Real.abs_cos_sub_cos_le (a * y) (a * x)
    rw [abs_sub_comm (a * y), ← mul_sub] at h3
    rcases le_total 1 |a * (x - y)| with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith [abs_nonneg (a * (x - y))]
  rw [cosine, cosine, ← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / a ^ 2)).trans_eq (by ring)

theorem damp_bound (i j : Fin N) (U : Window) (hs : 0 < s) (σ : SpinConfiguration N) :
    ‖window i j U σ‖ ^ 2 * damp i j U s σ ≤ 1 / s := by
  rw [damp, neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hs]
  have h1 := Real.add_one_le_exp (s * ‖window i j U σ‖ ^ 2)
  linarith

/-- The complex observable multiplying the two far legs. -/
def change (i j : Fin N) (m w : ℕ) (u s t : ℝ) (U : Window) (σ : SpinConfiguration N) : ℂ :=
  window i j U σ ^ 2 * (((cosine (t * 2 ^ m) (hard i j m u σ) -
    cosine (t * 2 ^ m) (soft i j m w σ)) * damp i j U (s / 2 ^ m) σ : ℝ) : ℂ)

theorem continuous_change (i j : Fin N) (m w : ℕ) (u s t : ℝ) (U : Window) :
    Continuous (change i j m w u s t U) :=
  ((continuous_window i j U).pow 2).mul (Complex.continuous_ofReal.comp
    ((((continuous_cosine _).comp (continuous_hard _ _)).sub
      ((continuous_cosine _).comp (continuous_soft _ _))).mul (continuous_damp _ _ _ _)))

theorem change_local (hQ : 1 ≤ Q) (hU : U.support ⊆ box (2 ^ (m + Q))) (w : ℕ) (u s t : ℝ)
    {σ τ : SpinConfiguration N} (he : Set.EqOn σ τ (box (2 ^ (m + Q)) : Set Site)) :
    change i j m w u s t U σ = change i j m w u s t U τ := by
  have h1 : Set.EqOn σ τ (box (2 ^ (m + 1)) : Set Site) :=
    he.mono (coe_subset.mpr (Ratio.box_mono (Nat.pow_le_pow_right two_pos (by omega))))
  simp only [change, damp, hard_local m u h1, soft_local m w h1,
    Ratio.window_local U (coe_subset.mpr hU) he]

theorem change_le (i j : Fin N) (m w : ℕ) (u : ℝ) (hs : 0 < s) (ht : 0 < t)
    (U : Window) (σ : SpinConfiguration N) :
    ‖change i j m w u s t U σ‖ ≤ 4 / (s * t ^ 2 * 2 ^ m) * min 1 |(gap i j m w u t σ).re| := by
  have hd : 0 < damp i j U (s / 2 ^ m) σ := Real.exp_pos _
  rw [change, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hd,
    mul_comm _ (damp _ _ _ _ _), ← mul_assoc, gap, Complex.re_ofReal_mul, Constant.gap_re]
  refine (mul_le_mul (damp_bound i j U (by positivity) σ)
    (cosine_change (by positivity) _ _) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

theorem tested_sub (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (m w : ℕ) (u s t : ℝ) (U W : Window) :
    tested i j ν U W (2 ^ m) s t (hard i j m u) -
      tested i j ν U W (2 ^ m) s t (soft i j m w) =
        ∫ σ, (change i j m w u s t U σ * window i j W σ ^ 2).re ∂ν.toMeasure := by
  have hi {F : SpinConfiguration N → ℝ} (hf : Continuous F) :
      Integrable (fun σ => field i j U W 0 σ *
        (cosine (t * 2 ^ m) (F σ) * damp i j U (s / 2 ^ m) σ)) ν.toMeasure :=
    ((continuous_field i j U W 0).mul (((continuous_cosine _).comp hf).mul
      (continuous_damp _ _ _ _))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [tested, tested, weigh, weigh, ← integral_sub (hi (continuous_hard m u))
    (hi (continuous_soft m w))]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [field, pow_zero, mul_one, change]
  rw [mul_comm (_ * ((_ : ℝ) : ℂ)), ← mul_assoc (window i j W σ ^ 2),
    Complex.re_mul_ofReal]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Mixed
end
