module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The two selected panel sizes eventually fit and their exponential tails beat every requested accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale

open Filter Real Meet
variable {l : Filter ℕ} {a F G : ℕ → ℝ} {c d D B : ℝ} {k N m M : ℕ}

def radius (a : ℕ → ℝ) (m s : ℕ) := ⌈exp (m*window a s)⌉₊

theorem bounded_radius (ha : PositiveScale l a) (m : ℕ) :
    Bounded l a (fun s => (radius a m s:ℝ)) := by
  obtain ⟨c,hc,h⟩ := (positive l a (Nat.cast_nonneg (α := ℝ) m)).add (constant ha zero_le_one) ha
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with s hs
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one (exp_pos _).le).le.trans hs.2⟩

theorem rapid_radius (ha : PositiveScale l a) (hm : 1 ≤ m) (hc : 0 < c) :
    Rapid l a (fun s => exp (-(c*(radius a m s:ℝ)))) := by
  intro d hd
  filter_upwards [ha.large,ha.window_top.eventually_ge_atTop (4*d/c)] with s hs hu
  refine ⟨(exp_pos _).le,exp_le_exp.mpr (neg_le_neg ?_)⟩
  have hl := zero_le_one.trans hs
  have he : exp (window a s/2) * exp (window a s/2) ≤ (radius a m s:ℝ) := by
    rw [← exp_add,add_halves]
    exact (exp_le_exp.mpr (le_mul_of_one_le_left hl (by exact_mod_cast hm :
      (1:ℝ) ≤ m))).trans (Nat.le_ceil _)
  have h₁ : 2*d ≤ c*exp (window a s/2) := by
    rw [div_le_iff₀ hc] at hu
    nlinarith only [hu,mul_le_mul_of_nonneg_left (add_one_le_exp (window a s/2)) hc.le,hc]
  have h₂ : window a s/2 ≤ exp (window a s/2) := by linarith [add_one_le_exp (window a s/2)]
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  rw [mul_assoc c] at h₃
  linarith only [h₃,mul_le_mul_of_nonneg_left he hc.le]

theorem room (ha : PositiveScale l a) (hm : 1 ≤ m) (hM : m+1 ≤ M) :
    ∀ᶠ s in l, 32 ≤ radius a m s ∧ 32*radius a m s ≤ 4*radius a M s := by
  filter_upwards [ha.window_top.eventually_ge_atTop 32] with s hs
  have hl : 0 ≤ window a s := by linarith
  have h₀ : 32 ≤ exp (window a s) := by linarith [add_one_le_exp (window a s)]
  have h₁ := exp_le_exp.mpr (le_mul_of_one_le_left hl (by exact_mod_cast hm : (1:ℝ) ≤ m))
  have h₂ : exp (m*window a s) * exp (window a s) ≤ (radius a M s:ℝ) := by
    rw [← exp_add]
    refine (exp_le_exp.mpr ?_).trans (Nat.le_ceil _)
    have hh : (m:ℝ)+1 ≤ M := by exact_mod_cast hM
    linarith [mul_le_mul_of_nonneg_right hh hl]
  constructor
  · exact_mod_cast (h₀.trans (h₁.trans (Nat.le_ceil (exp (m*window a s)))))
  have hx : (radius a m s:ℝ) ≤ exp (m*window a s)+1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
  have hy : 32*(radius a m s:ℝ) ≤ 4*(radius a M s:ℝ) := by
    linarith only [hx,h₂,h₁,h₀,mul_le_mul_of_nonneg_left h₀ (exp_pos (m*window a s)).le]
  exact_mod_cast hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Shift.Scale
end
