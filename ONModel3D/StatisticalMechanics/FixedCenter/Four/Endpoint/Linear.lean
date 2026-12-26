module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Definition

/-! The tilt ratio is a character of the additive group of the complex
plane. Its two linear coefficients satisfy the Gaussian compensation
identity for each time increment, including a zero-length increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

open Four.Normal (dot forward backward)

def bend (t : ℝ) (D Z : ℂ) := Complex.exp (dot (-t) Z D - dot 0 Z D)

theorem q_bend (t : ℝ) (A C Z : ℂ) : q t A C Z = bend t (A * conj C) Z := by
  rw [q, Normal.dot_mul, Normal.dot_mul, bend]

theorem q_one (t : ℝ) (A C : ℂ) : q t A C 1 = bend t A C := by
  rw [q, mul_one, bend]

theorem bend_add (t : ℝ) (D Z W : ℂ) : bend t D (Z+W) = bend t D Z * bend t D W := by
  unfold bend
  rw [Normal.dot_add, Normal.dot_add, ← Complex.exp_add]
  congr 1
  ring

theorem q_add (t : ℝ) (A C Z W : ℂ) : q t A C (Z+W) = q t A C Z * q t A C W := by
  simp only [q_bend, bend_add]

theorem q_zero (A C Z : ℂ) : q 0 A C Z = 1 := by simp [q]

theorem continuous_q (t : ℝ) (A C : ℂ) : Continuous (q t A C) := by
  unfold q Normal.dot
  fun_prop

def left (t : ℝ) (D : ℂ) := forward (-t) D - forward 0 D

def right (t : ℝ) (D : ℂ) := backward (-t) D - backward 0 D

theorem bend_eq (t : ℝ) (D Z : ℂ) :
    bend t D Z = Complex.exp (left t D * Z + right t D * conj Z) := by
  rw [bend, Normal.linear, Normal.linear, left, right]
  congr 1
  ring

theorem compensate (s t : ℝ) (D : ℂ) :
    left t D * ((s:ℂ) * D) + right t D * conj ((s:ℂ) * D) +
      2 * (s:ℂ) * left t D * right t D = 0 := by
  have h₁ : D = 2 * backward 0 D := by simp [backward]
  have h₂ : conj D = 2 * forward 0 D := by simp [forward]
  rw [map_mul, Complex.conj_ofReal]
  unfold left right
  linear_combination
    (s:ℂ) * (forward (-t) D - forward 0 D) * h₁ +
    (s:ℂ) * (backward (-t) D - backward 0 D) * h₂ +
    (s:ℂ)/2 * Normal.diagonal (-t) D - (s:ℂ)/2 * Normal.diagonal 0 D

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
