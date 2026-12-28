module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer a signed approximation of densities to a bound on
their squared Hellinger distance. No sign condition on the
smoothed density is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing

open Finset StatisticalMechanics
open scoped Real

def price (b : ℕ) : ℝ := 2 + 4 * mass b

theorem price_one (b : ℕ) : 1 ≤ price b := by
  unfold price
  linarith only [mass_pos b]

private theorem reduce {u v e m t : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (he : 0 ≤ e)
    (hm : 0 ≤ m) (ht : 0 ≤ t) (h : |u^2-v^2| ≤ e + m + 2*v*t) :
    (u-v)^2 ≤ e + m + 2*|u-v| * t := by
  rcases (add_nonneg hu hv).eq_or_lt with hs|hs
  · have h₁ : u = v := by linarith only [hu,hv,hs]
    rw [h₁,sub_self,abs_zero]
    simpa using add_nonneg he hm
  have hd : |u-v| ≤ u+v := abs_le.mpr
    ⟨by linarith only [hu],by linarith only [hv]⟩
  rw [sq_sub_sq,abs_mul,abs_of_nonneg hs.le] at h
  apply le_of_mul_le_mul_left _ hs
  have h₁ := mul_le_mul_of_nonneg_right hd (add_nonneg he hm)
  have h₂ := mul_nonneg hu (mul_nonneg (abs_nonneg (u-v)) ht)
  have h₃ := mul_le_mul_of_nonneg_left h (abs_nonneg (u-v))
  rw [← sq_abs]
  nlinarith only [h₁,h₂,h₃]

variable {b s : ℕ}

theorem density (hb : 1 ≤ b) (hs : 1 ≤ s) (f : Site → ℝ)
    (hf : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 ≤ a) :
    (√(f 0) - √a)^2 ≤ price b *
      (|K b s f - f 0| + ∑ x ∈ box (b*s), |w b s x| * (√(f x) - √a)^2) := by
  let U := box (b*s)
  let d (x : Site) := √(f x) - √a
  let P := ∑ x ∈ U, w b s x * d x
  let D := ∑ x ∈ U, |w b s x| * (d x)^2
  let Q := ∑ x ∈ U, w b s x * (d x)^2
  have hd : 0 ≤ D := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hp : P^2 ≤ mass b * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (total b hs) hd)
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul U
      (fun _ _ => abs_nonneg _) (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)) ?_
    intro x _
    rw [mul_pow,← mul_assoc,← sq,sq_abs]
  have hq : |Q| ≤ D := by
    refine (abs_sum_le_sum_abs ..).trans_eq (sum_congr rfl fun x _ => ?_)
    rw [abs_mul,abs_of_nonneg (sq_nonneg (d x))]
  have he : K b s f - a = Q + 2*√a*P := by
    change K b s f - a = _ + _ * (∑ x ∈ U, w b s x * d x)
    have ht : a = ∑ x ∈ U, w b s x * a := by
      rw [← sum_mul,show (∑ x ∈ U, w b s x) = 1 from sum hb hs,one_mul]

    conv_lhs => rw [ht]
    unfold K Q U
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have hx : f x - a = (d x)^2 + 2*√a*d x := by
      unfold d
      nlinarith only [Real.sq_sqrt (hf x),Real.sq_sqrt ha]
    rw [← mul_sub,hx]
    ring
  have hn : |(√(f 0))^2 - (√a)^2| ≤ |K b s f - f 0| + D + 2*√a*|P| := by
    rw [Real.sq_sqrt (hf 0),Real.sq_sqrt ha,add_assoc]
    refine (abs_sub_le (f 0) (K b s f) a).trans ?_
    rw [abs_sub_comm (f 0),he]
    refine add_le_add le_rfl ((abs_add_le ..).trans (add_le_add hq ?_))
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*√a by positivity)]
  have hr := reduce (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (abs_nonneg _) hd (abs_nonneg _) hn
  have h₁ := sq_nonneg (|√(f 0) - √a| - 2*|P|)
  rw [sub_sq,sq_abs,mul_pow,sq_abs] at h₁
  change (√(f 0) - √a)^2 ≤ price b * (|K b s f - f 0| + D)
  unfold price
  nlinarith only [hr,hp,h₁,mul_nonneg (mass_pos b).le (abs_nonneg (K b s f - f 0))]


theorem hellinger (hb : 1 ≤ b) (hs : 1 ≤ s) (f : Site → ℝ)
    (hf : ∀ x, 0 ≤ f x) :
    (√(f 0) - 1)^2 ≤ price b *
      (|K b s f - f 0| + ∑ x ∈ box (b*s), |w b s x| * (√(f x) - 1)^2) := by
  simpa only [Real.sqrt_one] using density hb hs f hf zero_le_one

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing
end
