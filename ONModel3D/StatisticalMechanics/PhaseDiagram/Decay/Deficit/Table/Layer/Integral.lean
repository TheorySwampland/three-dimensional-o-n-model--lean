module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Order.Interval.Finset.Nat

/-! Sums over geometric layers of a bounded monotone function against its
logarithmic integral, positive/rankgraph.md (3). The scales are written with
their logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer

open MeasureTheory


/-- The logarithmic integral in the logarithm of the scale. -/
theorem integral_log {f : ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R) :
    ∫ w in (1:ℝ)..R, f w / w = ∫ x in (0:ℝ)..Real.log R, f (Real.exp x) := by
  have hR0 : 0 < R := by linarith
  have himage : Real.exp '' Set.Ioc 0 (Real.log R) = Set.Ioc 1 R := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Real.one_lt_exp_iff.mpr hx.1, (Real.le_log_iff_exp_le hR0).mp hx.2⟩
    · intro hw
      have h0 : 0 < w := by linarith [hw.1]
      exact ⟨Real.log w, ⟨Real.log_pos hw.1, Real.log_le_log h0 hw.2⟩, Real.exp_log h0⟩
  rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le (Real.log_nonneg hR), ← himage,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioc
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  simp only [smul_eq_mul, abs_of_pos (Real.exp_pos x)]
  exact mul_div_cancel₀ _ (Real.exp_pos x).ne'

/-- Lower bounds on the consecutive intervals add up. -/
theorem sum_layer_le {F : ℝ → ℝ} (hF : ∀ a b, IntervalIntegrable F volume a b) (t : ℝ) (a : ℕ → ℝ)
    (J : ℕ) (h : ∀ j ∈ Finset.Icc 1 J, a j ≤ ∫ x in (j*t)..((j+1)*t), F x) :
    ∑ j ∈ Finset.Icc 1 J, a j ≤ ∫ x in t..((J+1)*t), F x := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← intervalIntegral.integral_add_adjacent_intervals
      (hF t ((J+1)*t)) (hF _ _)]
    refine add_le_add (ih fun j hj => h j ?_) ?_
    · exact Finset.Icc_subset_Icc le_rfl (Nat.le_succ J) hj
    · simpa using h (J+1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)

theorem integral_nonneg_of {F : ℝ → ℝ} (hF : ∀ x, 0 ≤ F x) {a b : ℝ} (h : a ≤ b) :
    0 ≤ ∫ x in a..b, F x := intervalIntegral.integral_nonneg h fun x _ => hF x

/-- The interval integral of a bounded nonnegative function grows at most linearly. -/
theorem integral_extend {F : ℝ → ℝ} (hF : Monotone F) (h0 : ∀ x, 0 ≤ F x) {B : ℝ} (hB : ∀ x, F x ≤ B)
    {T a b : ℝ} (ha : 0 ≤ a) (hb : T ≤ b) :
    ∫ x in a..b, F x ≤ (∫ x in (0:ℝ)..T, F x) + B * (b - T) := by
  have hi : ∀ a b, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable
  have h1 : ∫ x in a..b, F x ≤ ∫ x in (0:ℝ)..b, F x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 a) (hi a b)]
    linarith [integral_nonneg_of h0 ha]
  have h2 : ∫ x in T..b, F x ≤ B * (b - T) := by
    have := intervalIntegral.integral_mono_on hb (hi T b) (intervalIntegrable_const (c := B)) fun x _ => hB x
    simpa [mul_comm] using this
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T b)] at h1
  linarith

/-- The layers of a bounded monotone function at the enlarged scales, against the integral. -/
theorem enlarged_sum_le {F : ℝ → ℝ} (hF : Monotone F) (h0 : ∀ x, 0 ≤ F x) {B : ℝ} (hB : ∀ x, F x ≤ B)
    {t T ε e : ℝ} (ht : 0 < t) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (he : 0 ≤ e) {J : ℕ} (hJ : (J+1)*t ≤ T) :
    ∫ x in t..T, F (e*t + ε*T + (1-ε)*x) ≤ (1-ε)⁻¹ * ((∫ x in (0:ℝ)..T, F x) + B * (e*t)) := by
  have hε : 0 < 1 - ε := by linarith
  have hJ0 : (0:ℝ) ≤ J := Nat.cast_nonneg J
  have htT : t ≤ T := by nlinarith
  have hT : 0 ≤ T := by linarith
  rw [intervalIntegral.integral_comp_add_mul (fun x => F x) hε.ne', smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hε.le)
  have h := integral_extend hF h0 hB (T := T) (a := e*t+ε*T+(1-ε)*t) (b := e*t+ε*T+(1-ε)*T)
    (by positivity) (by nlinarith)
  refine h.trans (le_of_eq ?_)
  ring

/-- The sum over the layers of a bounded monotone function at the enlarged scales. -/
theorem enlarged_layer_le {F : ℝ → ℝ} (hF : Monotone F) (h0 : ∀ x, 0 ≤ F x) {B : ℝ}
    (hB : ∀ x, F x ≤ B) {t T ε e : ℝ} (ht : 0 < t) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (he : 0 ≤ e) {J : ℕ}
    (hJ : (J+1)*t ≤ T) : ∑ j ∈ Finset.Icc 1 J, t * F (e*t + ε*T + (1-ε)*(j*t)) ≤
      (1-ε)⁻¹ * ((∫ x in (0:ℝ)..T, F x) + B * (e*t)) := by
  have hε : 0 < 1 - ε := by linarith
  have hm : Monotone fun x => F (e*t + ε*T + (1-ε)*x) := fun x y h =>
    hF (by have := mul_le_mul_of_nonneg_left h hε.le; linarith)
  have hi : ∀ a b, IntervalIntegrable (fun x => F (e*t + ε*T + (1-ε)*x)) volume a b :=
    fun a b => hm.intervalIntegrable
  refine (sum_layer_le hi t _ J fun j _ => ?_).trans (le_trans ?_
    (enlarged_sum_le hF h0 hB ht hε0 hε1 he hJ))
  · have hle : (j:ℝ)*t ≤ (j+1)*t := by nlinarith
    have := intervalIntegral.integral_mono_on hle (intervalIntegrable_const
      (c := F (e*t + ε*T + (1-ε)*(j*t)))) (hi _ _) fun x hx => hm hx.1
    refine le_trans (le_of_eq ?_) this
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi t ((J+1)*t)) (hi _ T)]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hJ fun x _ => h0 _)

/-- The enlarged scales against the reduced scales: only a fraction `ε` of the integral is lost. -/
theorem difference_sum_le {F : ℝ → ℝ} (hF : Monotone F) (h0 : ∀ x, 0 ≤ F x) {B : ℝ}
    (hB : ∀ x, F x ≤ B) {t T ε e : ℝ} (ht : 0 < t) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (he : 0 ≤ e) {J : ℕ}
    (hJ0 : 1 ≤ J) (hJ : (J+1)*t ≤ T) :
    ∑ j ∈ Finset.Icc 1 J, t * (F (e*t + ε*T + (1-ε)*(j*t)) - F ((j-1)*t)) ≤
      ε * (1-ε)⁻¹ * (∫ x in (0:ℝ)..T, F x) + B * t * ((1-ε)⁻¹ * e + 2) := by
  have hε : 0 < 1 - ε := by linarith
  have hJ1 : (1:ℝ) ≤ J := by exact_mod_cast hJ0
  have h2 : 2*t ≤ T := by nlinarith
  have hm1 : Monotone fun x => F (e*t + ε*T + (1-ε)*x) := fun x y h =>
    hF (by have := mul_le_mul_of_nonneg_left h hε.le; linarith)
  have hm2 : Monotone fun x => F (x - 2*t) := fun x y h => hF (by linarith)
  have hi1 : ∀ a b, IntervalIntegrable (fun x => F (e*t + ε*T + (1-ε)*x)) volume a b :=
    fun a b => hm1.intervalIntegrable
  have hi2 : ∀ a b, IntervalIntegrable (fun x => F (x - 2*t)) volume a b := fun a b =>
    hm2.intervalIntegrable
  have hi : ∀ a b, IntervalIntegrable (fun x => F (e*t + ε*T + (1-ε)*x) - F (x - 2*t)) volume a b :=
    fun a b => (hi1 a b).sub (hi2 a b)
  have hs := sum_layer_le hi t (fun j => t * (F (e*t + ε*T + (1-ε)*(j*t)) - F ((j-1)*t))) J fun j _ => by
    have hle : (j:ℝ)*t ≤ (j+1)*t := by nlinarith
    have := intervalIntegral.integral_mono_on hle (intervalIntegrable_const
      (c := F (e*t + ε*T + (1-ε)*(j*t)) - F ((j-1)*t))) (hi _ _) fun x hx =>
        sub_le_sub (hm1 hx.1) (hF (by linarith [hx.2] : x - 2*t ≤ (j-1)*t))
    refine le_trans (le_of_eq ?_) this
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hext : ∫ x in t..((J+1)*t), (F (e*t + ε*T + (1-ε)*x) - F (x - 2*t)) ≤
      ∫ x in t..T, (F (e*t + ε*T + (1-ε)*x) - F (x - 2*t)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi t ((J+1)*t)) (hi _ T)]
    refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg hJ fun x hx => ?_)
    refine sub_nonneg.mpr (hF ?_)
    nlinarith [hx.2, mul_nonneg he ht.le, mul_nonneg hε0 (sub_nonneg.mpr hx.2)]
  have hlow : (∫ x in (0:ℝ)..T, F x) - B * (2*t) ≤ ∫ x in t..T, F (x - 2*t) := by
    rw [intervalIntegral.integral_comp_sub_right (fun x => F x)]
    have hi : ∀ a b, IntervalIntegrable F volume a b := fun a b => hF.intervalIntegrable
    have h3 : ∫ x in (T-2*t)..T, F x ≤ B * (2*t) := by
      have := intervalIntegral.integral_mono_on (by linarith : T - 2*t ≤ T) (hi _ _)
        (intervalIntegrable_const (c := B)) fun x _ => hB x
      simpa [mul_comm] using this
    have h4 := intervalIntegral.integral_add_adjacent_intervals (hi 0 (T-2*t)) (hi _ T)
    have h5 := intervalIntegral.integral_add_adjacent_intervals (hi (t-2*t) 0) (hi 0 (T-2*t))
    have h6 := integral_nonneg_of h0 (by linarith : t - 2*t ≤ 0)
    linarith
  have hup := enlarged_sum_le hF h0 hB ht hε0 hε1 he hJ
  rw [intervalIntegral.integral_sub (hi1 t T) (hi2 t T)] at hext
  refine hs.trans (hext.trans ((sub_le_sub hup hlow).trans (le_of_eq ?_)))
  have : (1-ε)⁻¹ = 1 + ε*(1-ε)⁻¹ := by field_simp; ring
  linear_combination (∫ x in (0:ℝ)..T, F x) * this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Layer
end
