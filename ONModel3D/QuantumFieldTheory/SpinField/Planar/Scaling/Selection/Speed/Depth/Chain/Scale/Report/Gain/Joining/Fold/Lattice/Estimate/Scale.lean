module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the order of differences before the size of the exterior panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Filter Real Meet
variable {l : Filter ℕ} {a : ℕ → ℝ} {L D d t E : ℝ} {m B C M K n j N W : ℕ}

theorem damp (hL : 1 ≤ L) (hm : m = 2*C+2) (hw : M+C+1 ≤ W)
    (hD : D ≤ exp L) (hd : 0 ≤ d) (ht : d ≤ exp (-((W:ℝ)*L))) :
    D*d^m * exp ((C:ℝ)*(((2*W:ℕ):ℝ)+2)*L) ≤ exp (-(M*L))^2 := by
  have h₁ : L ≥ 0 := zero_le_one.trans hL
  have h₂ : (M:ℝ)+C+1 ≤ W := by exact_mod_cast hw
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul hD (pow_le_pow_left₀ hd ht m) (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [← exp_natCast_mul,← exp_add,← exp_add,← exp_natCast_mul,exp_le_exp,hm]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right h₂ h₁,h₁]

theorem ratio (hL : 1 ≤ L) (ht : 8*t ≤ exp (W*L))
    (hN : exp (((2*W:ℕ):ℝ)*L) ≤ N) (ht' : 1 ≤ t) :
    t/((N/4:ℕ):ℝ) ≤ exp (-(W*L)) := by
  have hx : 1 ≤ exp (W*L) := one_le_exp_iff.mpr (by positivity)
  have hn : exp (W*L)*exp (W*L) ≤ (N:ℝ) := by
    rw [← exp_add,← add_mul,← two_mul]
    simpa using hN
  have h₁ : 8 ≤ (N:ℝ) := by nlinarith
  have h₂ : 8 ≤ N := by exact_mod_cast h₁
  have h₃ : (N:ℝ) ≤ 8*((N/4:ℕ):ℝ) := by exact_mod_cast (show N ≤ 8*(N/4) by omega)
  have hv : (0:ℝ) < (N/4:ℕ) := by exact_mod_cast (show 0 < N/4 by omega)
  rw [exp_neg,div_le_iff₀ hv,← div_eq_inv_mul,le_div_iff₀ (exp_pos _)]
  linarith only [mul_le_mul_of_nonneg_right ht (exp_pos (W*L)).le, hn, h₃]

theorem growth (ht : 0 ≤ t) (hL : 1 ≤ L) (hw : B+1 ≤ W) (h : t ≤ exp (B*L))
    (hE : E ≤ exp L) :
    E*t ≤ exp (W*L) := by
  have h₁ : 0 ≤ L := zero_le_one.trans hL
  have h₂ : (B:ℝ)+1 ≤ W := by exact_mod_cast hw
  have hm : L+B*L ≤ W*L := by linarith [mul_le_mul_of_nonneg_right h₂ h₁]
  exact (mul_le_mul hE h ht (exp_pos _).le).trans (by rw [← exp_add]; exact exp_le_exp.mpr hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
