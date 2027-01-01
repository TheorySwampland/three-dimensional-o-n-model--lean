module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Spend one power of the small parameter to retain exponential
decay when summing successive differences. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability

open Finset Real

variable {N M i d s t : ℕ} {B C D c a : ℝ}

def decay (c : ℝ) (t : ℕ) := c / ((t:ℝ)+1)

theorem decay_pos (hc : 0 < c) (t : ℕ) : 0 < decay c t := div_pos hc (by positivity)

theorem interpolate (ha : 0 < a) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h₀ : C ≤ D*(a^(t+1)*B)) (h₁ : C ≤ D*(exp (-(c*i))*B)) :
    C ≤ D*exp (-(decay c t*i))*(a^t*B) := by
  let e := exp (-(decay c t*i))
  have he : 0 ≤ e := (exp_pos _).le
  have heq : exp (-(c*i)) = e^(t+1) := by
    unfold e
    rw [← Real.exp_natCast_mul,Nat.cast_add,Nat.cast_one]
    congr 1
    have hx : decay c t * ((t:ℝ)+1) = c := div_mul_cancel₀ _ (by positivity)
    linear_combination (i:ℝ) * hx
  have hh : C ≤ D*(e*a^t*B) := by
    rcases le_total a e with h|h
    · rw [pow_succ'] at h₀
      exact h₀.trans (by gcongr)
    rw [heq,pow_succ'] at h₁
    exact h₁.trans (by gcongr)
  exact hh.trans_eq (by unfold e; ring)

def overhead (d t : ℕ) (c : ℝ) := 1+2*2^d*Reverse.mass d (decay c t)

theorem overhead_pos (d t : ℕ) (c : ℝ) : 0 < overhead d t c :=
  add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (by positivity) (Reverse.mass_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability
end
