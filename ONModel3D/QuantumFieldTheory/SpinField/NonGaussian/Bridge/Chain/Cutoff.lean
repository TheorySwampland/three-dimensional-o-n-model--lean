module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Erasure

/-! Truncate the near time at a tunable multiple of its unit. Only a fixed higher moment of the original inner bridge is needed for the tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

theorem tail {x y t R : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ R)
    (ht : 0 < t) (k : ℕ) :
    x * y ≤ t*y + R/t^k * x^(k+1) := by
  have hr := hy.trans h
  rcases le_total x t with hxt|htx
  · exact (mul_le_mul_of_nonneg_right hxt hy).trans (le_add_of_nonneg_right (by positivity))
  refine (mul_le_mul_of_nonneg_left h hx).trans ((le_trans ?_ (le_add_of_nonneg_left
    (mul_nonneg ht.le hy))))
  rw [pow_succ,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (show x*R*t^k ≤ x*R*x^k from mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le htx k) (by positivity)).trans_eq (by ring)

def timeMoment (q : I → ℝ) (D Y : Finset I) (m : ℝ) (k : ℕ) :=
  innerSum g q D (fun r => (elapsed q Y r / m)^k)

variable {m t : ℝ} {D Y : Finset I}

theorem cutoff_pair (hq : 0 ≤ q) (a : I) (D Y : Finset I) (hm : 0 < m) (ht : 0 < t)
    (k : ℕ) (i j : I) :
    see g q i j (fun r => elapsed q Y r * drop g q a D r) / m ≤
      t * see g q i j (drop g q a D) +
        row g q a D / t^k * see g q i j (fun r => (elapsed q Y r / m)^(k+1)) := by
  let f := drop g q a D
  let H (r) := (elapsed q Y r / m)^(k+1)
  have hf := continuous_drop g q a D
  have hc : Continuous H := ((continuous_elapsed q Y).div_const _).pow _
  have h₁ := integrable_end g hq i j (F := f) hf
  have h₂ := integrable_end g hq i j (F := H) hc
  have h := see_mono g hq i j
    (F := fun r => elapsed q Y r / m * f r)
    (H := fun r => t * f r + row g q a D / t^k * H r)
    (((continuous_elapsed q Y).div_const _).mul hf)
    ((continuous_const.mul hf).add (continuous_const.mul hc))
    fun r _ hu => tail (div_nonneg (elapsed_nonneg hu Y) hm.le)
      (drop_bounds g hu a D).1 (drop_bounds g hu a D).2 ht k
  unfold see at h
  rw [integral_add (h₁.const_mul t) (h₂.const_mul (row g q a D / t^k)),
    integral_const_mul,integral_const_mul] at h
  simp only [div_mul_eq_mul_div,integral_div] at h ⊢
  exact h

theorem cutoff (hq : 0 ≤ q) (hQ : q ≤ 1) (a : I) (D Y : Finset I)
    (hm : 0 < m) (ht : 0 < t) (k : ℕ) :
    outer g q a D (fun r => probe g q D Y - probe g r D Y) / m ≤
      t * outer g q a D (fun r => mag g q D - mag g r D) +
        row g q a D / t^k * timeMoment g q D Y m (k+1) := by
  rw [erase_probe g hq hQ,erase_mag g hq hQ]
  simp only [timeMoment,innerSum,outer,Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cutoff_pair g hq a D Y hm ht k i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
