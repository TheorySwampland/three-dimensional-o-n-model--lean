module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Noise.Series
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# A weighted approximation criterion for magnetic report tables
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation

variable {m : ℕ}

abbrev Values (m : ℕ) := Fin m → ℝ
abbrev Poly (m : ℕ) := MvPolynomial (Fin m) ℝ

/-- A polynomial whose error can be integrated under the uniform
quadratic-exponential estimate, even after taking the sixth power. -/
def Fit (f : Values m → ℝ) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ p : Poly m, ∀ y : Values m,
    |f y - MvPolynomial.eval y p| ≤ ε * Real.exp (a * ‖y‖ ^ 2)

variable {f g : Values m → ℝ} {a b ε : ℝ}

theorem Fit.const (c : ℝ) : Fit (fun _ : Values m => c) := by
  intro a _ ε hε
  refine ⟨MvPolynomial.C c, fun y => ?_⟩
  rw [MvPolynomial.eval_C, sub_self, abs_zero]
  positivity

theorem Fit.add (hf : Fit f) (hg : Fit g) : Fit (fun y => f y + g y) := by
  intro a ha ε hε
  obtain ⟨p,hp⟩ := hf a ha _ (half_pos hε)
  obtain ⟨q,hq⟩ := hg a ha _ (half_pos hε)
  refine ⟨p+q, fun y => ?_⟩
  rw [map_add, add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add (hp y) (hq y)).trans_eq (by ring))

private theorem product_error {x y p q δ F G w : ℝ} (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hw : 1 ≤ w) (hx : |x| ≤ F) (hy : |y| ≤ G)
    (hp : |x - p| ≤ δ*w) (hq : |y - q| ≤ δ*w) :
    |x*y - p*q| ≤ (F + G + 1) * δ * w^2 := by
  have h₀ := zero_le_one.trans hw
  have he : x*y - p*q = x*(y-q) + (x-p)*y - (x-p)*(y-q) := by ring
  rw [he]
  have h := (abs_sub (x*(y-q)+(x-p)*y) ((x-p)*(y-q))).trans
    (add_le_add (abs_add_le ..) le_rfl)
  simp only [abs_mul] at h
  have hF := (abs_nonneg _).trans hx
  have hG := (abs_nonneg _).trans hy
  refine h.trans (le_trans
    (add_le_add (add_le_add (mul_le_mul hx hq (abs_nonneg _) hF)
      (mul_le_mul hp hy (abs_nonneg _) (by positivity)))
      (mul_le_mul hp hq (abs_nonneg _) (by positivity))) ?_)
  have ha := le_mul_of_one_le_right (by positivity : 0 ≤ F*(δ*w) + δ*w*G) hw
  have hb := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ δ*w^2)
  linarith only [ha,hb]

theorem Fit.mul (hf : Fit f) (hg : Fit g) {F G : ℝ}
    (hF : ∀ y, |f y| ≤ F) (hG : ∀ y, |g y| ≤ G) :
    Fit (fun y => f y * g y) := by
  intro a ha ε hε
  have h₀ := (abs_nonneg _).trans (hF 0)
  have h₁ := (abs_nonneg _).trans (hG 0)
  let δ := min 1 (ε / (F+G+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp⟩ := hf _ (half_pos ha) _ hδ
  obtain ⟨q,hq⟩ := hg _ (half_pos ha) _ hδ
  refine ⟨p*q, fun y => ?_⟩
  rw [map_mul]
  have hw := Real.one_le_exp_iff.mpr (by positivity : 0 ≤ a/2 * ‖y‖^2)
  refine (product_error hδ (min_le_left _ _) hw (hF y) (hG y) (hp y) (hq y)).trans ?_
  rw [sq (Real.exp _), ← Real.exp_add, show a/2*‖y‖^2 + a/2*‖y‖^2 = a*‖y‖^2 by ring]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀' (by positivity : 0 < F+G+1)).mp
    (min_le_right 1 (ε/(F+G+1)))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Approximation
end
