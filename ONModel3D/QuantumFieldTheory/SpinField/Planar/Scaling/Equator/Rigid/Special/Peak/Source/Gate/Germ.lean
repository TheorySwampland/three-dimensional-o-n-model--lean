module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Gate.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Identify the derivatives with those of the compact model by
equality of germs after translation of the base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate

open Filter Real Motion
open QFTInfra.Foundation (Point)
open scoped Topology

def physical (s ε t u A : ℝ) (x y : Point 2) : Data :=
  (fixed s u x A,parameters (mark s u x) (ratio t s u x • y) (amplitude t s ε u x y))

theorem denom_eq {s : ℝ} (hs : 0 < s) (ε t u A : ℝ) (x y v : Point 2) :
    denom (physical s ε t u A x y) v =
      (polynomial (coeff s x A) v * (depth (mark s u x + ratio t s u x • y))⁻¹)^2 *
        (1+quadratic (mark s u (x+A • v) + ratio t s u (x+A • v) • y)) := by
  unfold denom physical fixed
  rw [displacement_eq _ _ _ _ _ _ _ (factor_pos hs.le x A v),quadratic_smul,
    ratio_change t hs,← smul_smul _ (ratio t s u x)]
  simp only [parameters,mark,smul_add,smul_smul]
  ring

theorem germ {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (t u A : ℝ) (x y : Point 2) :
    model (physical s ε t u A x y) =ᶠ[𝓝 0] fun v =>
      movingGate s ε (lengthLog t s (x+A • v) u) y := by
  refine (clipping (fixed s u x A) (mark s u x) (ratio t s u x • y)
    (amplitude t s ε u x y)).trans ?_
  filter_upwards with v
  rw [movingGate,exp_length_zero t hs,exp_shiftTime t hs.le,length t hs,U_eq,
    factor hs.le,factor (show 0 ≤ u^2*s by positivity)]
  congr 2
  change amplitude t s ε u x y * _ * polynomial (coeff (u^2*s) x A) v /
    denom (physical s ε t u A x y) v = _
  rw [denom_eq hs,amplitude]
  have he : 0 ≤ u^2*s := by positivity
  have h₀ := D_pos hs.le x
  have h₁ := D_pos he x
  have h₂ := factor_pos hs.le x A v
  have h₃ := factor_pos he x A v
  have h₄ := depth_pos (mark s u x + ratio t s u x • y)
  have h₅ := quadratic_nonneg (mark s u (x+A • v) + ratio t s u (x+A • v) • y)
  field_simp

theorem derivative {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (t u A : ℝ)
    (x y v : Point 2) (j : ℕ) :
    iteratedFDeriv ℝ j (fun w => movingGate s ε (lengthLog t s (x+A • w) u) y) v =
      iteratedFDeriv ℝ j (model (physical s ε t u A (x+A • v) y)) 0 := by
  let f := fun w => movingGate s ε (lengthLog t s (x+A • w) u) y
  have he : model (physical s ε t u A (x+A • v) y) =ᶠ[𝓝 0] fun w => f (v+w) := by
    simp only [f,smul_add,← add_assoc]
    exact germ hs hε t u A _ _
  rw [(he.iteratedFDeriv (𝕜 := ℝ) j).eq_of_nhds,iteratedFDeriv_comp_add_left,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Gate
end
