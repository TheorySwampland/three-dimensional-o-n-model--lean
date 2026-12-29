module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Gram
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! The first variation in one genuine bond contains both possible
extensions of a charge word. This gives a comparison with the covariance
at unit increment without changing any of the other bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Thermal Thermal.Heat
open Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Filter MeasureTheory
open scoped Topology

open XY.Current (fourier_product fourier_le_one)
open Collision.Replica.Ratio (fourier_deriv)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E] {A : E → ℝ}

def tag (i j : E) : ℝ := if i = j then 1 else 0

omit [Fintype E] in
theorem tag_nonneg (i j : E) : 0 ≤ tag i j := by
  unfold tag
  split <;> norm_num

omit [Fintype E] in
theorem vary (A : E → ℝ) (i : E) (t : ℝ) :
    decrease A (-tag i) t = A + t • tag i := by
  funext j
  simp [decrease,sub_eq_add_neg]

theorem mark_deriv (q : E → Charge I) (A : E → ℝ) (p : Charge I) (i : E) :
    HasDerivAt (fun t : ℝ => XY.fourier q (A+t • tag i) p)
      (mark (XY.fourier q A) p (q i)) 0 := by
  simpa [vary,fourier_product,tag,mark,ite_mul] using fourier_deriv q A (-tag i) p 0

theorem norm_deriv (q : E → Charge I) (A : E → ℝ) (i : E) :
    HasDerivAt (fun t : ℝ => partition q (A+t • tag i) 1)
      (partition q A 1 * XY.fourier q A (q i)) 0 := by
  have h := partition_deriv q A (-tag i) 1 0
  simp only [decrease_zero,vary] at h
  rw [XY.fourier,mul_div_cancel₀ _ (XY.partition_pos q A 1).ne']
  simpa [tiltExponent_apply,tag,ite_mul,coefficient] using h

omit [Fintype I] in
private theorem identity (w : Charge I → ℝ) (p r e : Charge I) :
    2*w e * mark w p r +
      ((mark w (p*r) e + mark w (p/r) e)/2 -
        (mark w p e*w r + w p*mark w r e)) =
      (mark w p (r*e) + mark w p (r/e))/2 +
        w e * mark w p r - w r * mark w p e := by
  have h₁ : p/r*e = p/(r/e) := by
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ac_rfl
  simp only [mark,mul_assoc,mul_div_assoc,h₁,div_div]
  ring

theorem mass_deriv (q : E → Charge I) (A : E → ℝ) (p r : Charge I) (i : E) :
    let w := XY.fourier q A
    HasDerivAt (fun t : ℝ => mass q (A+t • tag i) p r)
      (partition q A 1 ^ 2 *
        ((mark w p (r*q i) + mark w p (r/q i))/2 +
          w (q i) * mark w p r - w r * mark w p (q i))) 0 := by
  intro w
  have h₁ := ((mark_deriv q A (p*r) i).add (mark_deriv q A (p/r) i)).div_const 2
  have h₂ := h₁.sub ((mark_deriv q A p i).mul (mark_deriv q A r i))
  have h₃ := ((norm_deriv q A i).pow 2).mul h₂
  rw [← identity]
  simp only [zero_smul,add_zero] at h₃
  convert h₃ using 1
  · rfl
  simp only [w,mark]
  norm_num
  ring

theorem extend (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (p r : Charge I) (i : E) :
    let w := XY.fourier q A
    partition q A 1 ^ 2 * (mark w p (r*q i) + mark w p (r/q i)) ≤
      2 * (mass q (A+tag i) p r + partition q A 1 ^ 2 * mark w p (q i)) := by
  intro w
  have hg := (series q hA (tag_nonneg i) p r).derivative (mass_deriv q A p r i)
  rw [one_smul] at hg
  have h₁ := mul_nonneg (sq_nonneg (partition q A 1))
    (mul_nonneg (fourier_nonneg q hA (q i)) (mark_mem q hA p r).1)
  have h₂ := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (mark_mem q hA p (q i)).1 (fourier_le_one q A r))
    (sq_nonneg (partition q A 1))
  unfold w
  linarith only [hg,h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
