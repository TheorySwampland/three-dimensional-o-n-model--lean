module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Circle
import Mathlib.Tactic

/-! The sum over the integer time frequencies at a positive squared mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Real
variable {r : ℕ} {s u : ℝ}

def pole (s u : ℝ) (j : ℤ) := 1 / ((2 * π * j / s)^2 + u)

def response (s u : ℝ) := s * Real.exp (-s * √u) / (√u * (1 - Real.exp (-s * √u)))

theorem bose_scale (hs : 0 < s) (hu : 0 < u) :
    (s / (2 * π))^2 * (π * bose (s * √u / (2 * π)) / (s * √u / (2 * π))) =
      s / (2 * √u) + response s u := by
  have hd : 0 < 1 - Real.exp (-s * √u) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_neg_of_pos (by positivity)))
  rw [bose, mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0), ← neg_mul, response]
  generalize Real.exp (-s * √u) = q at hd ⊢
  field_simp
  ring

theorem pole_scale (hs : 0 < s) (hu : 0 < u) (j : ℤ) :
    pole s u j = (s / (2 * π))^2 * (1 / ((s * √u / (2 * π))^2 + (j : ℝ)^2)) := by
  have he : (s * √u / (2 * π))^2 + (j : ℝ)^2 =
      (s / (2 * π))^2 * ((2 * π * j / s)^2 + u) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hu.le]
    field_simp
    ring
  rw [he, pole]
  field_simp

theorem matsubara_real (hs : 0 < s) (hu : 0 < u) :
    HasSum (pole s u) (s / (2 * √u) + response s u) := by
  have h := (integer_circle (show 0 < s * √u / (2 * π) by positivity)).mul_left ((s/(2*π))^2)
  rw [bose_scale hs hu] at h
  exact h.congr_fun (pole_scale hs hu)

theorem matsubara (hr : 0 < r) (hu : 0 < u) :
    HasSum (fun j : ℤ => 1 / ((2 * Real.pi * j / r)^2 + u))
      ((r:ℝ)/(2*√u) + r*Real.exp (-(r:ℝ)*√u)/(√u*(1-Real.exp (-(r:ℝ)*√u)))) :=
  matsubara_real (Nat.cast_pos.mpr hr) hu

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
