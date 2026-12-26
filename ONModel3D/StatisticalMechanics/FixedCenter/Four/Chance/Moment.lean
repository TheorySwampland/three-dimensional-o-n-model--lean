module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance.Source

/-! One exponential moment controls both the excess and its square.
The room in the threshold absorbs the two extra endpoint contributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance

open Finset Moderate
variable {T : Type} [Fintype T] [DecidableEq T] {p h t D L : ℝ}

theorem positive_part (hL : 8 ≤ L) (x : ℝ) :
    max (x + 2 - L) 0 ≤ Real.exp (-L/2) * Real.exp x ∧
      max (x + 2 - L) 0 ^ 2 ≤ Real.exp (-L/2) * Real.exp x := by
  have h₂ : 4 ≤ Real.exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
    nlinarith only [Real.add_one_le_exp 1]
  have h₃ : 4 * Real.exp (x + 2 - L) ≤ Real.exp (-L/2) * Real.exp x := by
    refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨?_, ?_⟩
  · exact (max_le (by linarith [Real.add_one_le_exp (x + 2 - L), Real.exp_pos (x + 2 - L)] : x + 2 - L ≤
      4 * Real.exp (x + 2 - L)) (by positivity)).trans h₃
  · have h₄ : max (x + 2 - L) 0 ≤ 2 * Real.exp ((x + 2 - L)/2) :=
      max_le (by linarith only [Real.add_one_le_exp ((x + 2 - L)/2)]) (by positivity)
    refine (pow_le_pow_left₀ (le_max_right _ _) h₄ 2).trans (le_trans (le_of_eq ?_) h₃)
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    norm_num

theorem sum_majorant (hp : 0 ≤ p) (hp₁ : p ≤ 1) (d : T → ℝ) (hd : ∀ k, 0 ≤ d k)
    (hu : ∀ k, d k ≤ 1) {A : ℝ} (hA : 0 ≤ A) (F : (T → Bool) → ℝ)
    (hf : ∀ ω, F ω ≤ A * Real.exp (fluctuation p d ω)) :
    (∑ ω, coin p ω * F ω) ≤ A := by
  refine (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (hf ω) (Variance.coin_nonneg hp hp₁ ω)).trans ?_
  simp_rw [mul_left_comm (coin p _) A, ← mul_sum]
  exact mul_le_of_le_one_right hA (exp_fluctuation hp hp₁ d hd hu)

theorem moment (hp : 0 < p) (hp₁ : p ≤ 1/2) (hh : 0 < h) (he : h = p*t)
    (hL : 8 ≤ L) (hD : 0 ≤ D) (d : T → ℝ) (hd : ∀ k, 0 ≤ d k) (hu : ∀ k, d k ≤ D) :
    (∑ ω, coin p ω * excess h t (L-2) D d ω) ≤ t * Real.exp (-L/2) * D ∧
    (∑ ω, coin p ω * excess h t (L-2) D d ω ^ 2) ≤ (t*D)^2 * Real.exp (-L/2) := by
  rcases hD.eq_or_lt with hD | hD
  · subst D
    have hzero : d = fun _ => 0 := funext fun k => le_antisymm (hu k) (hd k)
    simp [excess, hzero]
  have ht : 0 < t := pos_of_mul_pos_right (hh.trans_eq he) hp.le
  let f (k : T) := d k / D
  have hf (k) : 0 ≤ f k := div_nonneg (hd k) hD.le
  have hf₁ (k) : f k ≤ 1 := (div_le_one hD).mpr (hu k)
  constructor
  · refine sum_majorant hp.le (by linarith) f hf hf₁ (by positivity) _ fun ω => ?_
    rw [scale_excess ht.le he hD, mul_right_comm t (Real.exp _), mul_assoc (t*D)]
    exact mul_le_mul_of_nonneg_left (positive_part hL (fluctuation p f ω)).1 (by positivity)
  · refine sum_majorant hp.le (by linarith) f hf hf₁ (by positivity) _ fun ω => ?_
    rw [scale_excess ht.le he hD, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (positive_part hL (fluctuation p f ω)).2 (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chance
end
