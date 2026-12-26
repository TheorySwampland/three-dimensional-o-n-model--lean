module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Orthogonal
import Mathlib.Tactic

/-! A single envelope handles the centered quadratic variations and the
Taylor remainders. Its integrated leading coefficient is quadratic in the
modulus parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh MeasureTheory

variable {ι : Type} [Fintype ι] {Δ : ℝ}

def majorant (a c Δ r : ℝ) :=
  4 * a ^ 2 * (Δ ^ 2 + r ^ 4) + 6 * c ^ 2 * (Δ ^ 4 + Δ ^ 2 * r ^ 2 + r ^ 6)

def leading (ι : Type) [Fintype ι] (a : ℝ) := 4 * a ^ 2 * (1 + moment ι 2)
def trailing (ι : Type) [Fintype ι] (c : ℝ) := 6 * c ^ 2 * (1 + moment ι 1 + moment ι 3)

private theorem square_two (x y : ℝ) : (x + y)^2 ≤ 2 * (x^2 + y^2) := by
  nlinarith [sq_nonneg (x - y)]

private theorem square_three (x y z : ℝ) : (x + y + z)^2 ≤ 3 * (x^2 + y^2 + z^2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

theorem square_envelope (a c Δ r : ℝ) : envelope a c Δ r ^ 2 ≤ majorant a c Δ r := by
  refine (square_two _ _).trans ?_
  rw [mul_pow, mul_pow, majorant]
  have h₁ := mul_le_mul_of_nonneg_left (square_two Δ (r^2)) (sq_nonneg a)
  have h₂ := mul_le_mul_of_nonneg_left (square_three (Δ^2) (Δ*r) (r^3)) (sq_nonneg c)
  linarith only [h₁,h₂]

theorem majorant_bound (ι : Type) [Fintype ι] (a c : ℝ) (hd : 0 ≤ Δ) (h1 : Δ ≤ 1) :
    Integrable (fun y : State ι => majorant a c Δ ‖y‖) (step ι Δ) ∧
    (∫ y : State ι, majorant a c Δ ‖y‖ ∂step ι Δ) ≤
      (leading ι a + trailing ι c * Δ) * Δ ^ 2 := by
  let μ := step ι Δ
  have h₂ := integrable_power ι Δ 2
  have h₄ := integrable_power ι Δ 4
  have h₆ := integrable_power ι Δ 6
  have ha : Integrable (fun y : State ι => Δ ^ 2 + ‖y‖ ^ 4) μ := (integrable_const _).add h₄
  have hb : Integrable (fun y : State ι => Δ ^ 4 + Δ ^ 2 * ‖y‖ ^ 2) μ :=
    (integrable_const _).add (h₂.const_mul _)
  have hc : Integrable (fun y : State ι => Δ ^ 4 + Δ ^ 2 * ‖y‖ ^ 2 + ‖y‖ ^ 6) μ := hb.add h₆
  refine ⟨(ha.const_mul _).add (hc.const_mul _), ?_⟩
  unfold majorant
  rw [integral_add (ha.const_mul _) (hc.const_mul _), integral_const_mul, integral_const_mul,
    integral_add (integrable_const _) h₄, integral_add hb h₆,
    integral_add (integrable_const _) (h₂.const_mul _), integral_const_mul]
  have hp := integral_power ι hd
  have hp₂ := hp 1
  have hp₄ := hp 2
  have hp₆ := hp 3
  norm_num at hp₂ hp₄ hp₆
  simp only [μ, integral_const, probReal_univ, one_smul, hp₂, hp₄, hp₆, leading, trailing]
  linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ c ^ 2 * Δ ^ 3 by positivity)]

theorem increment_bound {m : ℕ} (j : Fin m) (hd : 0 ≤ Δ) (h1 : Δ ≤ 1)
    {f : Sample m ι → ℝ} (hf : Measurable f) {a c : ℝ}
    (h : ∀ W, |f W| ≤ envelope a c Δ ‖W j‖) :
    SecondMoment (law m ι Δ) f ((leading ι a + trailing ι c * Δ) * Δ ^ 2) := by
  obtain ⟨hi,hb⟩ := majorant_bound ι a c hd h1
  have hp := increment_preserving (ι := ι) Δ j
  refine SecondMoment.of_sq_le hf (hp.integrable_comp_of_integrable hi) (fun W => ?_) ?_
  · exact (sq_le_sq' (abs_le.mp (h W)).1 (abs_le.mp (h W)).2).trans
      (square_envelope _ _ _ _)
  exact (hp.hasLaw.integral_comp hi.aestronglyMeasurable).trans_le hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
