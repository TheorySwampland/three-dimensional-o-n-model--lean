module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! The supremum over a complete ellipsoid and the trace, arrival/hilbert.md, (3) and
(4). The record inequality for every real combination of the readings gives a bound on
the square sum over any orthonormal family of combinations, in which the leading term
is not multiplied by the number of combinations. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open Finset

variable {n : ℕ}

/-- The value of a square matrix on a vector. -/
def form (n : ℕ) (S : ℕ → ℕ → ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ t ∈ range n, ∑ u ∈ range n, a t * a u * S t u

/-- The value of a row on a vector. -/
def pair (n : ℕ) (a B : ℕ → ℝ) : ℝ := ∑ t ∈ range n, a t * B t

theorem pair_sq_le (n : ℕ) (a B : ℕ → ℝ) :
    pair n a B ^ 2 ≤ (∑ t ∈ range n, a t ^ 2) * ∑ t ∈ range n, B t ^ 2 :=
  sum_mul_sq_le_sq_mul_sq _ _ _

theorem form_sq_le (n : ℕ) (E : ℕ → ℕ → ℝ) (a : ℕ → ℝ) :
    form n E a ^ 2 ≤
      (∑ t ∈ range n, a t ^ 2) ^ 2 * ∑ t ∈ range n, ∑ u ∈ range n, E t u ^ 2 := by
  have h : form n E a = ∑ q ∈ range n ×ˢ range n, (a q.1 * a q.2) * E q.1 q.2 := by
    rw [form, sum_product]
  rw [h, ← sum_product' (f := fun t u => E t u ^ 2)]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right (le_of_eq ?_)
    (sum_nonneg fun _ _ => sq_nonneg _))
  rw [sq, sum_mul_sum, ← sum_product']
  exact sum_congr rfl fun q _ => by ring

/-- The bound (3) for one record and one vector of the ellipsoid. -/
theorem ellipsoid {S E : ℕ → ℕ → ℝ} {B T a : ℕ → ℝ} {m l ε t e : ℝ} (hm : 0 ≤ m) (hl : 0 < l)
    (hε : 0 < ε) (hS : 0 ≤ form n S a) (ha : form n S a + ε * ∑ t ∈ range n, a t ^ 2 = 1)
    (hm0 : m = 0 → pair n a B = 0)
    (h : (pair n a B / m - pair n a T / l) ^ 2 ≤
      pair n a T ^ 2 / l ^ 2 + form n S a - form n E a / l)
    (ht : 0 ≤ t) (hT : ∑ t ∈ range n, T t ^ 2 ≤ t ^ 2) (he : 0 ≤ e)
    (hE : ∑ t ∈ range n, ∑ u ∈ range n, E t u ^ 2 ≤ e ^ 2) :
    |pair n a B| ≤ m * (1 + 2 * (t / √ε) / l + √(e / ε / l)) := by
  have hr : 0 < √ε := Real.sqrt_pos.mpr hε
  have hrr : √ε ^ 2 = ε := Real.sq_sqrt hε.le
  set A := ∑ t ∈ range n, a t ^ 2 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have hAe : A ≤ 1 / ε := by
    rw [le_div_iff₀ hε]
    linarith
  have h1 : |pair n a T| ≤ t / √ε := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [div_pow, hrr]
    calc pair n a T ^ 2 ≤ A * ∑ t ∈ range n, T t ^ 2 := pair_sq_le n a T
      _ ≤ 1 / ε * t ^ 2 := mul_le_mul hAe hT (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = t ^ 2 / ε := by ring
  have h2 : |form n E a| ≤ e / ε := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc form n E a ^ 2 ≤ A ^ 2 * ∑ t ∈ range n, ∑ u ∈ range n, E t u ^ 2 := form_sq_le n E a
      _ ≤ (1 / ε) ^ 2 * e ^ 2 := mul_le_mul (pow_le_pow_left₀ hA0 hAe 2) hE
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = (e / ε) ^ 2 := by ring
  rcases hm.eq_or_lt with h0 | hm
  · rw [hm0 h0.symm, abs_zero]
    positivity
  set x := pair n a T / l
  have hx : |x| ≤ t / √ε / l := by
    rw [abs_div, abs_of_pos hl]
    exact div_le_div_of_nonneg_right h1 hl.le
  have h3 : (pair n a B / m - x) ^ 2 ≤ (|x| + 1 + √(e / ε / l)) ^ 2 := by
    have h4 : -(form n E a / l) ≤ e / ε / l := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right ((neg_le_abs _).trans h2) hl.le
    have h5 : √(e / ε / l) ^ 2 = e / ε / l := Real.sq_sqrt (by positivity)
    have h6 : pair n a T ^ 2 / l ^ 2 = |x| ^ 2 := by rw [sq_abs, div_pow]
    have h7 : form n S a ≤ 1 := by nlinarith
    have h8 := Real.sqrt_nonneg (e / ε / l)
    have h9 := abs_nonneg x
    nlinarith [mul_nonneg h8 h9]
  have h4 : |pair n a B / m| ≤ 1 + 2 * (t / √ε) / l + √(e / ε / l) := by
    have h5 := abs_le_of_sq_le_sq h3 (by positivity)
    have h6 : |pair n a B / m| ≤ |pair n a B / m - x| + |x| := by
      simpa using abs_add_le (pair n a B / m - x) x
    have h7 : 2 * (t / √ε) / l = 2 * (t / √ε / l) := by ring
    linarith
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm] at h4
  linarith

/-- The averages over the translates, before the square is taken. -/
theorem average {ι : Type*} (X : Finset ι) {μ m l b : ι → ℝ} {l₀ C t e : ℝ}
    (hμ : ∀ x ∈ X, 0 ≤ μ x) (hm : ∀ x ∈ X, 0 ≤ m x) (hl : 0 < l₀) (hle : ∀ x ∈ X, l₀ ≤ l x)
    (hC : ∑ x ∈ X, μ x * m x ≤ C * l₀) (ht : 0 ≤ t) (he : 0 ≤ e)
    (hb : ∀ x ∈ X, |b x| ≤ m x * (1 + 2 * t / l x + √(e / l x))) :
    |∑ x ∈ X, μ x * b x| ≤ C * (l₀ + 2 * t + √(l₀ * e)) := by
  have h0 : √(e / l₀) = √(l₀ * e) / l₀ := by
    rw [show e / l₀ = (l₀ * e) / l₀ ^ 2 by field_simp, Real.sqrt_div' _ (sq_nonneg _),
      Real.sqrt_sq hl.le]
  have h1 (x) (hx : x ∈ X) : |μ x * b x| ≤ μ x * m x * (1 + 2 * t / l₀ + √(e / l₀)) := by
    rw [abs_mul, abs_of_nonneg (hμ x hx), mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hb x hx).trans
      (mul_le_mul_of_nonneg_left ?_ (hm x hx))) (hμ x hx)
    have := hle x hx
    gcongr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h1).trans ?_)
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right hC (by positivity)).trans (le_of_eq ?_)
  rw [h0]
  field_simp

/-- The passage from single vectors to the trace over an orthonormal family. -/
theorem trace {S : ℕ → ℕ → ℝ} {c : ℕ → ℕ → ℝ} {ε r : ℝ} {k : ℕ} {B : ℕ → ℝ}
    (hc : ∀ s < k, ∀ s' < k, (∑ t ∈ range n, ∑ u ∈ range n, c s t * c s' u * S t u) +
      ε * ∑ t ∈ range n, c s t * c s' t = if s = s' then 1 else 0)
    (h : ∀ a : ℕ → ℝ, form n S a + ε * ∑ t ∈ range n, a t ^ 2 = 1 → |pair n a B| ≤ r) :
    ∑ s ∈ range k, pair n (c s) B ^ 2 ≤ r ^ 2 := by
  set y : ℕ → ℝ := fun s => pair n (c s) B with hy
  set Y := ∑ s ∈ range k, y s ^ 2 with hY
  have hY0 : 0 ≤ Y := sum_nonneg fun _ _ => sq_nonneg _
  rcases hY0.eq_or_lt with h0 | hp
  · rw [← h0]
    positivity
  have hs : √Y ^ 2 = Y := Real.sq_sqrt hY0
  have hq : 0 < √Y := Real.sqrt_pos.mpr hp
  let a : ℕ → ℝ := fun t => ∑ s ∈ range k, y s / √Y * c s t
  have hf : form n S a + ε * ∑ t ∈ range n, a t ^ 2 =
      ∑ s ∈ range k, ∑ s' ∈ range k, y s / √Y * (y s' / √Y) *
        ((∑ t ∈ range n, ∑ u ∈ range n, c s t * c s' u * S t u) +
          ε * ∑ t ∈ range n, c s t * c s' t) := by
    have e1 : form n S a = ∑ s ∈ range k, ∑ s' ∈ range k, y s / √Y * (y s' / √Y) *
        ∑ t ∈ range n, ∑ u ∈ range n, c s t * c s' u * S t u := by
      calc form n S a = ∑ q ∈ range n ×ˢ range n, ∑ r ∈ range k ×ˢ range k,
            y r.1 / √Y * (y r.2 / √Y) * (c r.1 q.1 * c r.2 q.2 * S q.1 q.2) := by
            rw [form, ← sum_product' (f := fun t u => a t * a u * S t u)]
            refine sum_congr rfl fun q _ => ?_
            rw [sum_mul_sum, ← sum_product', sum_mul]
            exact sum_congr rfl fun r _ => by ring
        _ = ∑ r ∈ range k ×ˢ range k, ∑ q ∈ range n ×ˢ range n,
            y r.1 / √Y * (y r.2 / √Y) * (c r.1 q.1 * c r.2 q.2 * S q.1 q.2) := sum_comm
        _ = _ := by
            rw [sum_product]
            refine sum_congr rfl fun s _ => sum_congr rfl fun s' _ => ?_
            rw [← mul_sum, sum_product]
    have e2 : ∑ t ∈ range n, a t ^ 2 = ∑ s ∈ range k, ∑ s' ∈ range k, y s / √Y * (y s' / √Y) *
        ∑ t ∈ range n, c s t * c s' t := by
      calc ∑ t ∈ range n, a t ^ 2 = ∑ t ∈ range n, ∑ s ∈ range k, ∑ s' ∈ range k,
            y s / √Y * (y s' / √Y) * (c s t * c s' t) := by
            refine sum_congr rfl fun t _ => ?_
            rw [sq, sum_mul_sum]
            exact sum_congr rfl fun s _ => sum_congr rfl fun s' _ => by ring
        _ = _ := by
            rw [sum_comm]
            refine sum_congr rfl fun s _ => ?_
            rw [sum_comm]
            exact sum_congr rfl fun s' _ => by rw [mul_sum]
    rw [e1, e2, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun s' _ => by ring
  have h1 : form n S a + ε * ∑ t ∈ range n, a t ^ 2 = 1 := by
    rw [hf]
    calc _ = ∑ s ∈ range k, ∑ s' ∈ range k,
          y s / √Y * (y s' / √Y) * (if s = s' then 1 else 0) :=
          sum_congr rfl fun s hs' => sum_congr rfl fun s' hs'' => by
            rw [hc s (mem_range.mp hs') s' (mem_range.mp hs'')]
      _ = ∑ s ∈ range k, y s ^ 2 / Y := by
          refine sum_congr rfl fun s hs' => ?_
          rw [sum_eq_single s (fun s' _ h => by rw [ite_eq_right (Ne.symm h), mul_zero])
            (fun h => absurd hs' h), ite_eq_left rfl, mul_one, div_mul_div_comm, ← sq, ← sq, hs]
      _ = 1 := by rw [← sum_div, ← hY, div_self hp.ne']
  have h2 : pair n a B = √Y := by
    have : pair n a B = ∑ s ∈ range k, y s / √Y * y s := by
      calc pair n a B = ∑ t ∈ range n, ∑ s ∈ range k, y s / √Y * (c s t * B t) :=
            sum_congr rfl fun t _ => by
              rw [sum_mul]
              exact sum_congr rfl fun s _ => by ring
        _ = _ := by
            rw [sum_comm]
            exact sum_congr rfl fun s _ => by rw [← mul_sum]; rfl
    rw [this, sum_congr rfl fun s _ => (by ring : y s / √Y * y s = y s ^ 2 / √Y), ← sum_div, ← hY,
      Real.div_sqrt]
  have h3 := h a h1
  rw [h2, abs_of_pos hq] at h3
  calc Y = √Y ^ 2 := hs.symm
    _ ≤ r ^ 2 := pow_le_pow_left₀ hq.le h3 2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
