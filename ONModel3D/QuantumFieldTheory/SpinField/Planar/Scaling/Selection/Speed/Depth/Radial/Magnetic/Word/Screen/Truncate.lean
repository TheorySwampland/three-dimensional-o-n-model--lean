module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Dual

/-! A fourth moment of each density turns the bounded-test comparison into the quadratic estimate used by the strip determinant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset WordJet PowerSeries
open WordJet.Refine (project)
open WordJet.Shield (Near project_const project_eq)
open scoped Classical

variable {Ω B : Type} [Fintype Ω] {p : Ω → ℝ} {b : Ω → B}
    {F G : Ω → Direction} {d k : ℕ} {δ η K : ℝ}

theorem truncate (m : ℝ) (hm : 0 ≤ m) {t : ℝ} (ht : 0 < t) :
    m^2 ≤ t*m + m^4/t^2 := by
  rcases le_total m t with h|h
  · exact le_add_of_le_of_nonneg (by rw [sq]; exact mul_le_mul_of_nonneg_right h hm) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity : 0 < t^2)).mpr ?_)
  rw [show (4:ℕ)=2+2 by decide,pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h 2) (sq_nonneg _)

theorem diff_fourth (k : ℕ) (f g : Direction) :
    testNorm k 1 (f-g)^4 ≤ 16 * (testNorm k 1 f^4 + testNorm k 1 g^4) := by
  have hh := map_sub_le_add (testNorm k 1) f g
  rcases le_total (testNorm k 1 f) (testNorm k 1 g) with h|h
  · refine (pow_le_pow_left₀ (apply_nonneg _ _) (hh.trans (add_le_add h le_rfl)) 4).trans ?_
    rw [← two_mul,mul_pow,show (2:ℝ)^4=16 by norm_num]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)
  refine (pow_le_pow_left₀ (apply_nonneg _ _) (hh.trans (add_le_add le_rfl h)) 4).trans ?_
  rw [← two_mul,mul_pow,show (2:ℝ)^4=16 by norm_num]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)

theorem diff_sum (hp : ∀ x ∈ univ, 0 ≤ p x) (k : ℕ)
    {R : ℝ} (hf : ∑ x, p x * testNorm k 1 (F x)^4 ≤ K)
    (hg : ∑ x, p x * testNorm k 1 (G x)^4 ≤ R) :
    ∑ x, p x * testNorm k 1 (F x-G x)^4 ≤ 16*(K+R) := by
  refine (sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (diff_fourth k (F x) (G x)) (hp x hx)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hf hg) (by norm_num : (0:ℝ) ≤ 16))
  rw [← sum_add_distrib,mul_sum]
  exact sum_le_sum fun _ _ => le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
