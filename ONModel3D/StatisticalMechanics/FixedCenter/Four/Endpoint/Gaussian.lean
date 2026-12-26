module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint.Linear

/-! A drifted Gaussian increment has mean tilt one. The first
application leaves the branch starting point, and the second restores
the original bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint

open MeasureTheory Finset Four.Stream
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {s Δ β t p B : ℝ} {A C D : ℂ}

theorem integrable_bend (t : ℝ) (D : ℂ) (s : ℝ) (a : ℂ) :
    Integrable (bend t D) (Normal.gauss s a) := by
  rw [← Normal.integrable_shift s a]
  simp only [bend_add]
  simp only [bend_eq]
  exact (Normal.integrable_mgf s _ _).const_mul _

theorem integrable_q (t : ℝ) (A C : ℂ) (s : ℝ) (a : ℂ) :
    Integrable (q t A C) (Normal.gauss s a) := by
  rw [show q t A C = bend t (A * conj C) from funext (q_bend t A C)]
  exact integrable_bend _ _ _ _

theorem integral_bend (hs : 0 ≤ s) (t : ℝ) (D Z : ℂ) :
    (∫ W, bend t D W ∂Normal.gauss s (Z + (s:ℂ)*D)) = bend t D Z := by
  rw [← Normal.integral_shift]
  simp only [bend_add]
  rw [integral_const_mul, bend_eq t D ((s:ℂ)*D)]
  simp_rw [bend_eq]
  rw [Normal.integral_mgf hs, mul_assoc, ← Complex.exp_add, compensate, Complex.exp_zero, mul_one]

theorem integral_q (hs : 0 ≤ s) (t : ℝ) (A C : ℂ) :
    (∫ Z, q t A C Z ∂law s (A * conj C)) = q t A C 1 := by
  simp only [q_bend, law, integral_bend hs]

theorem integral_increment (hs : 0 ≤ s) (t : ℝ) (A C : ℂ) :
    (∫ Z, q t A C Z ∂increment s (A * conj C)) = 1 := by
  simp only [q_bend, increment]
  simpa only [zero_add, show bend t (A * conj C) 0 = 1 by simp [bend_eq]] using
    integral_bend hs t (A * conj C) 0

theorem integrable_original (β t : ℝ) (A D : ℂ) :
    Integrable (fun C => q t A C 1) (Normal.gauss β ((β:ℂ) * (A+D))) := by
  simp only [q_one]
  exact integrable_bend _ _ _ _

theorem original (hβ : 0 ≤ β) (t : ℝ) (A D : ℂ) :
    (∫ C, q t A C 1 ∂Normal.gauss β ((β:ℂ) * (A+D))) =
      Complex.exp ((β:ℂ) * (Normal.dot t A D - Normal.dot 0 A D)) := by
  simp only [q_one]
  rw [add_comm A D, mul_add, integral_bend hβ, bend, Normal.dot_neg,
    show Normal.dot 0 ((β:ℂ)*D) A = Normal.dot 0 A ((β:ℂ)*D) by
      simpa only [neg_zero] using Normal.dot_neg 0 ((β:ℂ)*D) A]
  simp only [Normal.dot, map_mul, Complex.conj_ofReal]
  congr 1
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Endpoint
end
