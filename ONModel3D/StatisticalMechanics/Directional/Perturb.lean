module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! The weighted triangle bound for the noise and exceptional outcomes
in ising-ii/random.md, lines 86–91. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {ι : Type*} [Fintype ι] {b c r : ℝ}

theorem weighted_add_sq_le (p f g : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : (∑ i, p i * (f i)^2) ≤ b^2)
    (hg : (∑ i, p i * (g i)^2) ≤ c^2) :
    (∑ i, p i * (f i + g i)^2) ≤ (b+c)^2 := by
  have hfg : (∑ i, p i * f i * g i) ≤ b*c := by
    apply le_of_sq_le_sq _ (mul_nonneg hb hc)
    rw [mul_pow]
    refine le_trans ?_ (mul_le_mul hf hg
      (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (sq_nonneg _))
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
      (fun i _ => le_of_eq (by ring))
  have he (i : ι) : p i * (f i + g i)^2 =
      p i * (f i)^2 + 2 * (p i * f i * g i) + p i * (g i)^2 := by ring
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact (add_le_add (add_le_add hf (mul_le_mul_of_nonneg_left hfg zero_le_two)) hg).trans_eq
    (by ring)

theorem perturb_sq_le (p f k : ι → ℝ) (g : ι → Prop) [DecidablePred g]
    (hp : ∀ i, 0 ≤ p i) (hp₁ : ∑ i, p i = 1) (hf : ∀ i, 0 ≤ f i)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (hfk : ∀ i, f i ≤ k i + c + (if g i then 0 else 1))
    (hk : (∑ i, p i * (k i)^2) ≤ b^2)
    (hg : (∑ i, p i * (if g i then 0 else 1)) ≤ r^2) :
    (∑ i, p i * (f i)^2) ≤ (b+c+r)^2 := by
  have hkc := weighted_add_sq_le p k (fun _ => c) hp hb hc hk
    (by rw [← Finset.sum_mul, hp₁, one_mul])
  refine le_trans ?_ (weighted_add_sq_le p (fun i => k i + c) (fun i => if g i then 0 else 1)
    hp (add_nonneg hb hc) hr hkc ?_)
  · exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hf i) (hfk i) 2) (hp i)
  · simpa only [ite_pow, zero_pow (by decide : (2:ℕ) ≠ 0), one_pow] using hg

end QFTModel.ONModel3D.StatisticalMechanics.Directional
