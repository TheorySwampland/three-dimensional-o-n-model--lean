module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Sign

/-! The first and third coefficients of the negative directional logarithmic derivative. Only the fourth power sum of the zero-source polynomial enters the estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q u v : ℝ[X]} {a b : ℝ} {m n : ℕ}

def first (p q : ℕ → ℝ) := p 1 * q 0 - q 1

def third (p q : ℕ → ℝ) :=
  -q 3 + p 1 * q 2 + (p 2 - p 1^2) * q 1 +
    (p 1^3 - 2*p 1*p 2 + p 3) * q 0

theorem fourth (c : ℕ → ℝ) :
    powerSum c 3 = c 1^4 - 4*c 1^2*c 2 + 4*c 1*c 3 + 2*c 2^2 - 4*c 4 := by
  norm_num [powerSum_eq c 3,powerSum_eq c 2,powerSum_eq c 1,powerSum_eq c 0,Finset.sum_range_succ]
  ring

theorem split_blade (h₀ : p.eval 0 = 1) (ha : p.IsRoot a) :
    ∃ u : ℝ[X], u.eval 0 = 1 ∧ p = u - C a⁻¹ * (X*u) ∧
      blade p a = C (-a⁻¹)*u := by
  have hn : a ≠ 0 := by
    intro he
    exact one_ne_zero (h₀.symm.trans (he ▸ ha : p.IsRoot 0))
  have ht : C a⁻¹ * C a = (1 : ℝ[X]) := by rw [← map_mul,inv_mul_cancel₀ hn,map_one]
  refine ⟨C (-a) * blade p a,?_,?_,?_⟩
  · have he := congrArg (fun q : ℝ[X] => q.eval 0) (mul_blade ha)
    simpa only [eval_mul,eval_sub,eval_X,zero_sub,eval_C,h₀] using he
  · calc
      _ = (X-C a) * blade p a := (mul_blade ha).symm
      _ = _ := by rw [map_neg]; linear_combination -(X * blade p a) * ht
  rw [← mul_assoc,← map_mul,neg_mul_neg,inv_mul_cancel₀ hn,map_one,one_mul]

theorem coeff_sub (a : ℝ) (u : ℝ[X]) (n : ℕ) :
    (u - C a * (X*u)).coeff (n+1) = u.coeff (n+1) - a * u.coeff n := by
  rw [Polynomial.coeff_sub,coeff_C_mul,coeff_X_mul]

theorem blade_read (h₀ : p.eval 0 = 1) (ha : p.IsRoot a) :
    first p.coeff (blade p a).coeff = a⁻¹^2 ∧
      third p.coeff (blade p a).coeff = a⁻¹^4 := by
  obtain ⟨r,hr,he,hb⟩ := split_blade h₀ ha
  rw [hb,he]
  norm_num [first,third,coeff_sub,coeff_C_mul,coeff_zero_eq_eval_zero,hr]
  constructor <;> ring

theorem root_bound (hs : p.Splits) (h₀ : p.eval 0 = 1) (ha : p.IsRoot a) :
    a⁻¹^4 ≤ powerSum p.coeff 3 := by
  obtain ⟨r,hr,he,_⟩ := split_blade h₀ ha
  have hp : p ≠ 0 := fun h => by simp [h] at h₀
  have hr' : r.Splits := hs.of_dvd hp
    ⟨1 - C a⁻¹ * X,he.trans (by ring)⟩
  have hn : 0 ≤ powerSum r.coeff 3 :=
    powerSum_nonneg (c := r.coeff) (subset_closure ⟨r,hr',hr,rfl⟩) 1
  refine le_trans (le_add_of_nonneg_right hn : a⁻¹^4 ≤ _) ?_
  rw [he,fourth,fourth]
  norm_num [coeff_sub,coeff_zero_eq_eval_zero,hr]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
