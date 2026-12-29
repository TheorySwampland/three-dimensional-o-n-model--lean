module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Square
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
import Mathlib.Tactic.Linarith

/-! Recover the two signal coordinates from the magnetic reading.
The scalar error is paired with a measurable score using Cauchy–Schwarz. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare

open MeasureTheory
open scoped Real

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {ρ : ProbabilityMeasure X} {g D : X → ℝ} {v m : X → Fin 2 → ℝ} {a c Z θ : ℝ}

def reward (ρ : ProbabilityMeasure X) (g : X → ℝ) (m : X → Fin 2 → ℝ) (θ : ℝ) : ℝ :=
  θ^2/2 * ∑ i : Fin 2, (∫ x, g x*m x i ∂ρ.toMeasure)^2

omit [TopologicalSpace X] [CompactSpace X] [BorelSpace X] in
theorem reward_nonneg (ρ : ProbabilityMeasure X) (g : X → ℝ) (m : X → Fin 2 → ℝ) (θ : ℝ) :
    0 ≤ reward ρ g m θ :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem coordinate (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 2)
    (hD : Continuous D) (hd : ∀ x, 0 ≤ D x)
    (hv : ∀ i, Continuous fun x => v x i) (hm : ∀ i, Continuous fun x => m x i)
    (he : ∀ x i, |m x i - a*v x i| ≤ Z*√(D x)) (i : Fin 2) :
    (a*(∫ x, g x*v x i ∂ρ.toMeasure))^2 ≤ 2*(∫ x, g x*m x i ∂ρ.toMeasure)^2 +
      2*Z^2*(∫ x, g x^2*D x ∂ρ.toMeasure) := by
  let w := fun x => g x * (m x i - a*v x i)
  have hi : Integrable (fun x => w x^2) ρ.toMeasure := by
    simp only [w,mul_pow]
    exact masked (hg.pow_const 2) (square_bound hg') (((hm i).sub (continuous_const.mul (hv i))).pow 2)
  have hh := integral_mono hi
    ((masked (μ := ρ.toMeasure) (hg.pow_const 2) (square_bound hg') hD).const_mul (Z^2))
    (fun x => show w x^2 ≤ Z^2 * (g x^2 * D x) from by
      have hs := pow_le_pow_left₀ (abs_nonneg _) (he x i) 2
      rw [sq_abs,mul_pow,Real.sq_sqrt (hd x)] at hs
      unfold w
      rw [mul_pow,mul_left_comm (Z^2)]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _))
  rw [integral_const_mul] at hh
  have hs := OrderedPhase.Wick.abs_integral_mul_le_sqrt (f := w) (g := fun _ => (1:ℝ)) hi
    (integrable_const _)
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at hs
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at h₁
  have hi₁ := masked (μ := ρ.toMeasure) hg hg' (hm i)
  have hi₂ := masked (μ := ρ.toMeasure) hg hg' (hv i)
  have heq : (∫ x, w x ∂ρ.toMeasure) = (∫ x, g x * m x i ∂ρ.toMeasure) -
      a * (∫ x, g x * v x i ∂ρ.toMeasure) := by
    simp only [w,mul_sub,mul_left_comm (g _) a]
    rw [integral_sub hi₁ (hi₂.const_mul a), integral_const_mul]
  rw [heq] at h₁
  linarith only [h₁,hh,sq_nonneg (2*(∫ x, g x*m x i ∂ρ.toMeasure) -
    a*(∫ x, g x*v x i ∂ρ.toMeasure))]

private theorem pair {M N V W E : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hs : 128*c ≤ θ*a) (hE : 0 ≤ E)
    (h₀ : (a*V)^2 ≤ 2*M^2 + 2*E) (h₁ : (a*W)^2 ≤ 2*N^2 + 2*E) :
    (c*(|V|+|W|))^2 ≤ 1/1024*(θ^2/2*(M^2+N^2)) + 8*E := by
  have he := pow_le_pow_left₀ (mul_nonneg (by norm_num) hc) hs 2
  have h₂ := mul_le_mul_of_nonneg_right he (sq_nonneg (|V|+|W|))
  have h₃ : (|V|+|W|)^2 ≤ 2*(V^2+W^2) := by
    linarith only [sq_abs V,sq_abs W,sq_nonneg (|V|-|W|)]
  have h₄ := mul_le_mul_of_nonneg_left h₃ (pow_nonneg (mul_pos hθ ha).le 2)
  have h₅ := mul_le_mul_of_nonneg_left (add_le_add h₀ h₁) (sq_nonneg θ)
  have h₆ := mul_le_mul_of_nonneg_right
    (show θ^2 ≤ 1 by simpa using pow_le_pow_left₀ hθ.le hθ' 2) hE
  linarith only [h₂,h₄,h₅,h₆,hE,mul_nonneg (sq_nonneg θ)
    (add_nonneg (sq_nonneg M) (sq_nonneg N))]

theorem magnetic (hg : Measurable g) (hg' : ∀ x, |g x| ≤ 2)
    (hD : Continuous D) (hd : ∀ x, 0 ≤ D x)
    (hv : ∀ i, Continuous fun x => v x i) (hm : ∀ i, Continuous fun x => m x i)
    (ha : 0 < a) (hc : 0 ≤ c) (hθ : 0 < θ) (hθ' : θ ≤ 1) (_hZ : 0 ≤ Z)
    (hs : 128*c ≤ θ*a) (he : ∀ x i, |m x i - a*v x i| ≤ Z*√(D x)) :
    (c*(∑ i : Fin 2, |∫ x, g x * v x i ∂ρ.toMeasure|))^2 ≤
      1/1024 * reward ρ g m θ + 8*Z^2*(∫ x, g x^2 * D x ∂ρ.toMeasure) := by
  have hE : 0 ≤ Z^2*(∫ x, g x^2 * D x ∂ρ.toMeasure) :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (hd x))
  have h := coordinate (ρ := ρ) hg hg' hD hd hv hm he
  simp only [reward, Fin.sum_univ_two]
  rw [mul_assoc (8:ℝ) (Z^2)]
  apply pair ha hc hθ hθ' hs hE
  · simpa only [mul_assoc] using h 0
  · simpa only [mul_assoc] using h 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare
end
