module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Even
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform approximation of the weight `1 / (t + κ)` by one polynomial for all measures on the
half line with moments of the order `B ^ p * (p !) ^ 2`, lemma five of decay-vanish.md, section
five. Only finitely many moments are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight

open Finset MeasureTheory Polynomial

/-- The growth of the first `J` moments. -/
structure Growth (B : ℝ) (J : ℕ) (m : Measure ℝ) : Prop where
  half : ∀ᵐ t ∂m, 0 ≤ t
  integrable : ∀ p ≤ J, Integrable (fun t => t ^ p) m
  bound : ∀ p ≤ J, ∫ t, t ^ p ∂m ≤ B ^ (p + 1) * (p.factorial : ℝ) ^ 2

theorem Growth.mono {B : ℝ} {J K : ℕ} {m : Measure ℝ} (h : Growth B K m) (hJ : J ≤ K) :
    Growth B J m :=
  ⟨h.half, fun p hp => h.integrable p (hp.trans hJ), fun p hp => h.bound p (hp.trans hJ)⟩

theorem series_sqrt {c t : ℝ} (ht : 0 ≤ t) (J : ℕ) :
    series c J √t = ∑ p ∈ range (J + 1), (c ^ 2) ^ p / (2 * p).factorial * t ^ p := by
  rw [series]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_pow, pow_mul, pow_mul √t, Real.sq_sqrt ht]
  ring

/-- A power of the series, with the weights `1 / 2 ^ (p + 1)`. -/
theorem series_pow_le {c t : ℝ} (ht : 0 ≤ t) (J : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    series c J √t ^ r ≤ ∑ p ∈ range (J + 1), (1 / 2) ^ (p + 1) *
      (2 ^ (p + 1) * ((c ^ 2) ^ p / (2 * p).factorial * t ^ p)) ^ r := by
  let w (p : ℕ) : ℝ := (1 / 2) ^ (p + 1)
  let x (p : ℕ) : ℝ := 2 ^ (p + 1) * ((c ^ 2) ^ p / (2 * p).factorial * t ^ p)
  have hw0 (p : ℕ) : 0 < w p := by positivity
  set W := ∑ p ∈ range (J + 1), w p with hWd
  have hW0 : 0 < W := sum_pos (fun p _ => hw0 p) nonempty_range_add_one
  have hW : W ≤ 1 := by
    have h1 (n : ℕ) : ∑ p ∈ range n, w p = 1 - (1 / 2) ^ n := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; simp only [w]; ring
    rw [hWd, h1]
    linarith [show (0 : ℝ) < (1 / 2) ^ (J + 1) by positivity]
  have hx (p : ℕ) : 0 ≤ x p := by positivity
  have h2 : series c J √t = W * ∑ p ∈ range (J + 1), w p / W * x p := by
    rw [series_sqrt ht, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    have h3 : w p * 2 ^ (p + 1) = 1 := by simp only [w]; rw [← mul_pow]; norm_num
    simp only [x]
    field_simp
    linear_combination -(c ^ 2) ^ p * t ^ p * h3
  have h3 := Real.pow_arith_mean_le_arith_mean_pow (range (J + 1)) (fun p => w p / W) x
    (fun p _ => by positivity) (by rw [← sum_div, div_self hW0.ne']) (fun p _ => hx p) r
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [h2, mul_pow]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
  have h4 : ∑ p ∈ range (J + 1), w p / W * x p ^ (n + 1) =
      W⁻¹ * ∑ p ∈ range (J + 1), w p * x p ^ (n + 1) := by
    rw [mul_sum]
    exact sum_congr rfl fun p _ => by ring
  rw [h4, ← mul_assoc, pow_succ, mul_assoc (W ^ n), mul_inv_cancel₀ hW0.ne', mul_one]
  exact mul_le_of_le_one_left (sum_nonneg fun p _ => mul_nonneg (hw0 p).le (pow_nonneg (hx p) _))
    (pow_le_one₀ hW0.le hW)

theorem factorial_mul_le (p r : ℕ) :
    (((p * r).factorial : ℕ) : ℝ) ≤ (3 * r) ^ (p * r) * (p.factorial : ℝ) ^ r := by
  have h1 : (((p * r).factorial : ℕ) : ℝ) ≤ ((p * r : ℕ) : ℝ) ^ (p * r) := by
    exact_mod_cast Nat.factorial_le_pow (p * r)
  have h2 : (p : ℝ) ^ p ≤ 3 ^ p * p.factorial := by
    have h3 := Real.pow_div_factorial_le_exp (p : ℝ) (Nat.cast_nonneg p) p
    rw [div_le_iff₀ (by positivity)] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← mul_one (p : ℝ), Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) p
  calc _ ≤ _ := h1
    _ = ((p : ℝ) ^ p) ^ r * (r : ℝ) ^ (p * r) := by push_cast; rw [mul_pow, ← pow_mul]
    _ ≤ (3 ^ p * p.factorial) ^ r * (r : ℝ) ^ (p * r) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

theorem factorial_sq_le (p : ℕ) : (p.factorial : ℝ) ^ 2 ≤ (2 * p).factorial := by
  rw [sq, two_mul]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add p p)

/-- The integral of a power of the series. -/
theorem integral_series {B c : ℝ} (hB : 0 < B) {r J : ℕ} (hr : 1 ≤ r)
    (hc : 18 * c ^ 2 * r ^ 2 * B ≤ 1) {m : Measure ℝ} (h : Growth B (J * r) m) :
    Integrable (fun t => series c J √t ^ r) m ∧ ∫ t, series c J √t ^ r ∂m ≤ 2 ^ r * B := by
  let a (p : ℕ) : ℝ := (1 / 2) ^ (p + 1) * (2 ^ (p + 1) * ((c ^ 2) ^ p / (2 * p).factorial)) ^ r
  have ha (p : ℕ) : 0 ≤ a p := by positivity
  have hle : ∀ᵐ t ∂m, series c J √t ^ r ≤ ∑ p ∈ range (J + 1), a p * t ^ (p * r) := by
    filter_upwards [h.half] with t ht
    refine (series_pow_le ht J hr).trans_eq (sum_congr rfl fun p _ => ?_)
    simp only [a]
    rw [← mul_assoc (2 ^ (p + 1) : ℝ), mul_pow _ (t ^ p), ← pow_mul t, mul_assoc]
  have hpr (p : ℕ) (hp : p ∈ range (J + 1)) : p * r ≤ J * r :=
    Nat.mul_le_mul_right r (Nat.lt_succ_iff.mp (mem_range.mp hp))
  have hi : Integrable (fun t => ∑ p ∈ range (J + 1), a p * t ^ (p * r)) m :=
    integrable_finsetSum _ fun p hp => (h.integrable _ (hpr p hp)).const_mul _
  have hm : AEStronglyMeasurable (fun t => series c J √t ^ r) m := by
    refine Continuous.aestronglyMeasurable ?_
    unfold series
    fun_prop
  have hi' : Integrable (fun t => series c J √t ^ r) m := hi.mono' hm (hle.mono fun t ht => by
    rwa [Real.norm_of_nonneg (pow_nonneg (series_nonneg _ _ _) _)])
  refine ⟨hi', (integral_mono_ae hi' hi hle).trans ?_⟩
  rw [integral_finsetSum _ fun p hp => (h.integrable _ (hpr p hp)).const_mul _]
  have hterm (p : ℕ) (hp : p ∈ range (J + 1)) :
      ∫ t, a p * t ^ (p * r) ∂m ≤ (1 / 2) ^ (p + 1) * (2 ^ r * B) := by
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h.bound _ (hpr p hp)) (ha p)).trans ?_
    simp only [a]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : (((p * r).factorial : ℕ) : ℝ) ^ 2 ≤ (3 * r) ^ (2 * (p * r)) * ((2 * p).factorial : ℝ) ^ r := by
      calc _ ≤ ((3 * r) ^ (p * r) * (p.factorial : ℝ) ^ r) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (factorial_mul_le p r) 2
        _ = (3 * r) ^ (2 * (p * r)) * ((p.factorial : ℝ) ^ 2) ^ r := by
            rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]; ring_nf
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (factorial_sq_le p) r)
              (by positivity)
    have hf : (0 : ℝ) < ((2 * p).factorial : ℝ) ^ r := by positivity
    calc (2 ^ (p + 1) * ((c ^ 2) ^ p / ((2 * p).factorial : ℝ))) ^ r *
          (B ^ (p * r + 1) * (((p * r).factorial : ℕ) : ℝ) ^ 2) ≤
          (2 ^ (p + 1) * ((c ^ 2) ^ p / ((2 * p).factorial : ℝ))) ^ r *
          (B ^ (p * r + 1) * ((3 * r) ^ (2 * (p * r)) * ((2 * p).factorial : ℝ) ^ r)) := by gcongr
      _ = 2 ^ r * B * (18 * c ^ 2 * r ^ 2 * B) ^ (p * r) := by
          have e1 : (18 * c ^ 2 * (r : ℝ) ^ 2 * B) ^ (p * r) =
              2 ^ (p * r) * (c ^ 2) ^ (p * r) * (3 * r) ^ (2 * (p * r)) * B ^ (p * r) := by
            rw [pow_mul (3 * (r : ℝ)), ← mul_pow, ← mul_pow, ← mul_pow]
            congr 1
            ring
          rw [e1, mul_pow, div_pow, ← pow_mul, ← pow_mul, add_mul, one_mul, pow_add, pow_succ]
          field_simp
          ring
      _ ≤ 2 ^ r * B := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hc)
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul]
  refine mul_le_of_le_one_left (by positivity) ?_
  have h1 (n : ℕ) : ∑ p ∈ range n, ((1 : ℝ) / 2) ^ (p + 1) = 1 - (1 / 2) ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [h1]
  linarith [show (0 : ℝ) < (1 / 2) ^ (J + 1) by positivity]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight
end
