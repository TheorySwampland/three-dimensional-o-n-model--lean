module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Trace
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Closed

/-! The lower bound of an open chain of layers with positive weights. The ends
cost a bounded factor, and every step gains the norm of the transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory
open FixedCenter.Large.Charge
open FixedCenter.Large.Cylinder (tail lift iterate_ofReal)
open scoped ComplexConjugate

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y]
  [BorelSpace Y] [SecondCountableTopology Y] {μ : Measure Y} [IsProbabilityMeasure μ]
  {K : C(Y × Y, ℂ)} {K₀ G : C(Y × Y, ℝ)} {b f g : C(Y, ℝ)} {φ : ℕ → C(Y, ℝ)} {c : ℕ → ℝ}
  {c₀ c₁ : ℝ}


/-- The real transfer. -/
abbrev real (μ : Measure Y) [IsProbabilityMeasure μ] (K₀ : C(Y × Y, ℝ)) : C(Y, ℝ) → C(Y, ℝ) :=
  FixedCenter.Large.Cylinder.act μ K₀

theorem real_mono (hK : ∀ p, 0 ≤ K₀ p) (h : ∀ x, f x ≤ g x) (x : Y) :
    real μ K₀ f x ≤ real μ K₀ g x := by
  have hs (f : C(Y, ℝ)) : Continuous fun y => K₀ (x, y) * f y :=
    (K₀.continuous.comp (continuous_const.prodMk continuous_id)).mul f.continuous
  exact integral_mono ((hs f).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hs g).integrable_of_hasCompactSupport (.of_compactSpace _))
    fun y => mul_le_mul_of_nonneg_left (h y) (hK _)

theorem iterate_mono (hK : ∀ p, 0 ≤ K₀ p) (n : ℕ) (h : ∀ x, f x ≤ g x) (x : Y) :
    (real μ K₀)^[n] f x ≤ (real μ K₀)^[n] g x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact real_mono hK ih x

theorem iterate_nonneg (hK : ∀ p, 0 ≤ K₀ p) (n : ℕ) (h : ∀ x, 0 ≤ f x) (x : Y) :
    0 ≤ (real μ K₀)^[n] f x := by
  induction n generalizing x with
  | zero => exact h x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact integral_nonneg fun y => mul_nonneg (hK _) (ih y)

theorem iterate_smul (n : ℕ) (a : ℝ) (f : C(Y, ℝ)) (x : Y) :
    (real μ K₀)^[n] (a • f) x = a * (real μ K₀)^[n] f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change ∫ y, K₀ (x, y) * (real μ K₀)^[n] (a • f) y ∂μ = a * ∫ y, K₀ (x, y) * _ ∂μ
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [ih]
    ring

/-- The weights of the layers only cost their smallest values. -/
theorem iterate_le_tail (hG : ∀ p, 0 ≤ G p) (hb : ∀ x, 0 ≤ b x)
    (hK : ∀ x y, K₀ (x, y) = b x * G (x, y) * b y)
    (hφ : ∀ l x, Real.exp (-c l) * (b x * b x) ≤ φ l x) (n l : ℕ) (x : Y) :
    Real.exp (-∑ k ∈ Finset.range (n + 1), c (l + k)) * (b x * (real μ K₀)^[n] b x) ≤
      tail μ φ (fun _ => G) n l x := by
  have hK0 (p : Y × Y) : 0 ≤ K₀ p := by
    rw [hK p.1 p.2]
    exact mul_nonneg (mul_nonneg (hb _) (hG _)) (hb _)
  induction n generalizing l x with
  | zero =>
    refine le_trans (le_of_eq ?_) (hφ l x)
    simp
  | succ n ih =>
    let S := ∑ k ∈ Finset.range (n + 1), c (l + 1 + k)
    let I := (real μ K₀)^[n] b
    have hI : ∀ y, 0 ≤ I y := iterate_nonneg hK0 n hb
    have hc1 : Continuous fun y => G (x, y) * (Real.exp (-S) * (b y * I y)) :=
      (G.continuous.comp (continuous_const.prodMk continuous_id)).mul
        ((b.continuous.mul I.continuous).const_mul _)
    have hc2 : Continuous fun y => G (x, y) * tail μ φ (fun _ => G) n (l + 1) y :=
      (G.continuous.comp (continuous_const.prodMk continuous_id)).mul (tail μ φ _ n (l + 1)).continuous
    have h1 : ∫ y, G (x, y) * (Real.exp (-S) * (b y * I y)) ∂μ ≤
        ∫ y, G (x, y) * tail μ φ (fun _ => G) n (l + 1) y ∂μ :=
      integral_mono (hc1.integrable_of_hasCompactSupport (.of_compactSpace _))
        (hc2.integrable_of_hasCompactSupport (.of_compactSpace _))
        fun y => mul_le_mul_of_nonneg_left (ih (l + 1) y) (hG _)
    have h2 : 0 ≤ ∫ y, G (x, y) * (Real.exp (-S) * (b y * I y)) ∂μ :=
      integral_nonneg fun y => mul_nonneg (hG _) (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (hb y) (hI y)))
    have h3 : (real μ K₀)^[n + 1] b x = ∫ y, K₀ (x, y) * I y ∂μ := by
      rw [Function.iterate_succ_apply']
      rfl
    change _ ≤ φ l x * ∫ y, G (x, y) * tail μ φ (fun _ => G) n (l + 1) y ∂μ
    refine le_trans (le_of_eq ?_) (mul_le_mul (hφ l x) h1 h2
      ((mul_nonneg (Real.exp_pos _).le (mul_nonneg (hb x) (hb x))).trans (hφ l x)))
    rw [h3, Finset.sum_range_succ' _ (n + 1), add_zero, neg_add, Real.exp_add]
    rw [show ∑ k ∈ Finset.range (n + 1), c (l + (k + 1)) = S from
      Finset.sum_congr rfl fun k _ => congrArg c (by omega)]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hK x y]
    ring

theorem pow_lift (hK : ∀ p, K p = (K₀ p : ℂ)) (n : ℕ) (f : C(Y, ℝ)) (x : Y) :
    ((op μ K) ^ n) (lift f) x = ((real μ K₀)^[n] f x : ℂ) := by
  have h := iterate_ofReal (ρ := μ) hK n (g := lift f) (f := f) (fun _ => rfl) x
  refine Eq.trans ?_ h
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply', mul_apply_eq_comp,
      ih (iterate_ofReal (ρ := μ) hK n (g := lift f) (f := f) (fun _ => rfl) x)]
    rfl

theorem moment_lift (hK : ∀ p, K p = (K₀ p : ℂ)) (n : ℕ) (f : C(Y, ℝ)) :
    moment μ (op μ K) (lift f) n = ∫ x, f x * (real μ K₀)^[n] f x ∂μ := by
  rw [moment, dot]
  have h : (fun y => conj (lift f y) * ((op μ K ^ n) (lift f)) y) =
      fun y => ((f y * (real μ K₀)^[n] f y : ℝ) : ℂ) := by
    funext y
    rw [pow_lift hK]
    change conj (f y : ℂ) * _ = _
    rw [Complex.conj_ofReal, Complex.ofReal_mul]
  rw [h, integral_complex_ofReal, Complex.ofReal_re]

/-- The cyclic chain is controlled by the open one. -/
theorem cycle_le_moment (hK : ∀ p, K p = (K₀ p : ℂ)) (hK0 : ∀ p, 0 ≤ K₀ p) (hb : ∀ x, 0 ≤ b x)
    (hc : 0 ≤ c₁) (h1 : ∀ x y, K₀ (x, y) ≤ c₁ * b x) (n : ℕ) :
    cycle μ K n ≤ c₁ ^ 2 * ∫ x, b x * (real μ K₀)^[n] b x ∂μ := by
  let q (y : Y) : C(Y, ℝ) := ⟨fun x => K₀ (x, y), K₀.continuous.comp (Continuous.prodMk_left y)⟩
  have hq (y : Y) : column K y = lift (q y) := ContinuousMap.ext fun x => hK (x, y)
  have hb' (y : Y) : moment μ (op μ K) (column K y) n ≤
      c₁ ^ 2 * ∫ x, b x * (real μ K₀)^[n] b x ∂μ := by
    rw [hq, moment_lift hK, ← integral_const_mul]
    have hs (f : C(Y, ℝ)) : Continuous fun x => f x * (real μ K₀)^[n] f x :=
      f.continuous.mul ((real μ K₀)^[n] f).continuous
    refine integral_mono ((hs _).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((hs b).const_mul _).integrable_of_hasCompactSupport (.of_compactSpace _)) fun x => ?_
    have h2 := iterate_mono (μ := μ) hK0 n (f := q y) (g := c₁ • b) (fun x => h1 x y) x
    rw [iterate_smul] at h2
    refine (mul_le_mul (h1 x y) h2 (iterate_nonneg hK0 n (fun x => hK0 _) x)
      (mul_nonneg hc (hb x))).trans_eq ?_
    ring
  have hn : 0 ≤ c₁ ^ 2 * ∫ x, b x * (real μ K₀)^[n] b x ∂μ :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x => mul_nonneg (hb x) (iterate_nonneg hK0 n hb x))
  by_cases hi : Integrable (fun y => moment μ (op μ K) (column K y) n) μ
  · refine (integral_mono hi (integrable_const _) hb').trans_eq ?_
    simp
  · rw [cycle, integral_undef hi]
    exact hn

/-- The norm of a positive kernel is at least its smallest value. -/
theorem le_top (hK : ∀ p, K p = (K₀ p : ℂ)) (h0 : ∀ p, c₀ ≤ K₀ p) : c₀ ≤ top μ K := by
  have h := (bounded_top (μ := μ) K).2 (lift 1)
  rw [moment_lift hK, moment_lift hK] at h
  have h1 : ∫ x, (1 : C(Y, ℝ)) x * (real μ K₀)^[0] 1 x ∂μ = 1 := by simp
  rw [h1, mul_one] at h
  refine le_trans ?_ h
  have h2 (x : Y) : c₀ ≤ (real μ K₀)^[1] 1 x := by
    change c₀ ≤ ∫ y, K₀ (x, y) * 1 ∂μ
    simp only [mul_one]
    have h3 : Continuous fun y => K₀ (x, y) := K₀.continuous.comp (continuous_const.prodMk continuous_id)
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const c₀)
      (h3.integrable_of_hasCompactSupport (.of_compactSpace _)) fun y => h0 _)
    simp
  simp only [ContinuousMap.one_apply, one_mul]
  refine le_trans (le_of_eq ?_) (integral_mono (integrable_const c₀)
    (((real μ K₀)^[1] 1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) h2)
  simp

/-- The lower bound of a chain of `n` steps. -/
theorem le_chain (hG : ∀ p, 0 ≤ G p) (hb : ∀ x, 0 ≤ b x)
    (hK : ∀ x y, K₀ (x, y) = b x * G (x, y) * b y) (hC : ∀ p, K p = (K₀ p : ℂ))
    (hH : Hermitian K) (hP : Positive μ (op μ K))
    (hφ : ∀ l x, Real.exp (-c l) * (b x * b x) ≤ φ l x) (hc0 : 0 < c₀) (h0 : ∀ p, c₀ ≤ K₀ p)
    (hc1 : 0 < c₁) (h1 : ∀ x y, K₀ (x, y) ≤ c₁ * b x) (n : ℕ) :
    top μ K ^ n * (c₀ / c₁) ^ 2 ≤ Real.exp (∑ k ∈ Finset.range (n + 1), c k) *
      ∫ x, tail μ φ (fun _ => G) n 0 x ∂μ := by
  have hK0 (p : Y × Y) : 0 ≤ K₀ p := hc0.le.trans (h0 p)
  have ht := le_top (μ := μ) hC h0
  have e1 := (top_pow_le_cycle hH hP n).trans (cycle_le_moment (μ := μ) hC hK0 hb hc1.le h1 n)
  have e2 : ∫ x, b x * (real μ K₀)^[n] b x ∂μ ≤ Real.exp (∑ k ∈ Finset.range (n + 1), c k) *
      ∫ x, tail μ φ (fun _ => G) n 0 x ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono ((b.continuous.mul ((real μ K₀)^[n] b).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (((tail μ φ (fun _ => G) n 0).continuous.const_mul
        _).integrable_of_hasCompactSupport (.of_compactSpace _)) fun x => ?_
    have h2 := mul_le_mul_of_nonneg_left (iterate_le_tail (μ := μ) hG hb hK hφ n 0 x)
      (Real.exp_pos (∑ k ∈ Finset.range (n + 1), c k)).le
    simp only [zero_add] at h2
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h2
    exact h2
  calc
    top μ K ^ n * (c₀ / c₁) ^ 2 ≤ top μ K ^ n * (top μ K / c₁) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_right ht hc1.le) 2) (pow_nonneg (top_nonneg K) n)
    _ = top μ K ^ (n + 2) / c₁ ^ 2 := by rw [div_pow, pow_add]; ring
    _ ≤ _ := (div_le_iff₀' (pow_pos hc1 2)).mpr (e1.trans (mul_le_mul_of_nonneg_left e2 (sq_nonneg _)))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
