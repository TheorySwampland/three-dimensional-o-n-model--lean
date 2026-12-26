module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign.Fiber
import Mathlib.Tactic

/-! Truncating at a fixed exponential scale leaves an affine bound in the
one-point function and two exponential moments. This allows the amplitude
and the outer-spin averages to be taken successively. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign

open Real

def tail (R x : ℝ) : ℝ :=
  exp (1 / (4 * R) * x) + exp (-(1 / (4 * R)) * x)

def price (R K p l : ℝ) : ℝ :=
  4 * R * (8 * (K + 1) ^ 2 * (exp (-K) + p) + 32 * exp (-K) * (K + 1) * l)

def constant : ℝ := 8192

theorem constant_pos : 0 < constant := by norm_num [constant]

theorem tail_nonneg (R x : ℝ) : 0 ≤ tail R x := by unfold tail; positivity

theorem continuous_tail (R : ℝ) : Continuous (tail R) := by unfold tail; fun_prop

variable {R K p l s r : ℝ}

private theorem tail_sq (K : ℝ) (x : ℝ) :
    x ^ 2 ≤ 4 * K ^ 2 + 16 * exp (-K) * (exp x + exp (-x)) := by
  by_cases h : |x| ≤ 2 * K
  · have h1 := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [sq_abs] at h1
    exact (h1.trans_eq (by ring : (2 * K) ^ 2 = 4 * K ^ 2)).trans
      (le_add_of_nonneg_right (by positivity))
  have h2 : |x| ≤ 4 * exp ((|x| - K) / 2) := by
    linarith only [not_le.mp h, Real.add_one_le_exp ((|x| - K) / 2)]
  have h3 := mul_self_le_mul_self (abs_nonneg _) h2
  rw [← sq, sq_abs, mul_mul_mul_comm, ← Real.exp_add, add_halves, sub_eq_neg_add,
    Real.exp_add, ← mul_assoc, show (4:ℝ) * 4 = 16 by norm_num] at h3
  have h4 : exp |x| ≤ exp x + exp (-x) := by
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩ <;> rw [hx] <;>
      first | exact le_add_of_nonneg_left (exp_pos _).le | exact le_add_of_nonneg_right (exp_pos _).le
  exact h3.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans
    (le_add_of_nonneg_left (by positivity)))

theorem square_le (hR : 0 < R) (K : ℝ) (x : ℝ) :
    x ^ 2 ≤ (4 * R) ^ 2 * (4 * K ^ 2 + 16 * exp (-K) * tail R x) := by
  have h := tail_sq K (1 / (4 * R) * x)
  rw [← neg_mul] at h
  exact (le_of_eq (by field_simp : x ^ 2 = (4 * R) ^ 2 * (1 / (4 * R) * x) ^ 2)).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _))

theorem cost_le (hR : 0 < R) (hK : 0 ≤ K) (hp : 0 ≤ p) (hp1 : p ≤ 1) (hl : 0 ≤ l)
    (hs : s ≤ (4 * R) ^ 2 * (4 * K ^ 2 + 16 * exp (-K) * l)) :
    (exp (-K) + 3 * (K + 1) * p) * √s ≤ price R K p l := by
  let B := K + 1
  let δ := exp (-K)
  have hB : 1 ≤ B := by unfold B; linarith
  have hB0 := zero_le_one.trans hB
  have hδ : 0 ≤ δ := (exp_pos _).le
  have hδ1 : δ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hw : √s ≤ 4 * R * (2 * B + 8 * δ * l) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hs.trans ?_⟩
    rw [mul_pow (4 * R)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right hB (mul_nonneg hδ hl)
    have h2 : K ^ 2 ≤ B ^ 2 := by gcongr; unfold B; linarith
    change 4 * K ^ 2 + 16 * δ * l ≤ _
    nlinarith only [h1, h2, mul_nonneg hδ hl, sq_nonneg (δ * l)]
  have ha : δ + 3 * B * p ≤ 4 * B := by
    linarith only [hδ1, hB, mul_le_of_le_one_right hB0 hp1]
  have hb : δ + 3 * B * p ≤ 4 * B * (δ + p) := by
    linarith only [mul_le_mul_of_nonneg_right hB hδ, mul_nonneg hB0 hδ, mul_nonneg hB0 hp]
  refine (mul_le_mul_of_nonneg_left hw (by positivity)).trans ?_
  calc
    _ = 4 * R * ((δ + 3 * B * p) * (2 * B) + (δ + 3 * B * p) * (8 * δ * l)) := by
      unfold δ B
      ring
    _ ≤ 4 * R * ((4 * B * (δ + p)) * (2 * B) + 4 * B * (8 * δ * l)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hb (by positivity))
        (mul_le_mul_of_nonneg_right ha (by positivity))) (by positivity)
    _ = _ := by unfold price δ B; ring

theorem scale_price (hR : 0 < R) (hK : 0 ≤ K) (hl : 0 ≤ l) (hr : r ≤ 1) :
    r * price R K p l ≤ price R K (r * p) l := by
  unfold price
  have h1 : 0 ≤ 4 * R * (8 * (K + 1) ^ 2 * exp (-K) + 32 * exp (-K) * (K + 1) * l) := by
    positivity
  linarith only [mul_le_of_le_one_left h1 hr]

theorem price_le (hR : 0 < R) (hK : 0 ≤ K) (hp : p ≤ exp (-K)) (hl : l ≤ 32) :
    price R K p l ≤ constant * exp (-K) * (1 + K) ^ 2 * R := by
  unfold price
  calc
    _ ≤ 4 * R * (8 * (K + 1) ^ 2 * (exp (-K) + exp (-K)) +
      32 * exp (-K) * (K + 1) ^ 2 * 32) := by
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · gcongr
      · exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (by nlinarith : K + 1 ≤ (K + 1) ^ 2) (by positivity)) (by norm_num))
    _ = 4160 * exp (-K) * (1 + K) ^ 2 * R := by ring
    _ ≤ _ := by gcongr; norm_num [constant]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sign
