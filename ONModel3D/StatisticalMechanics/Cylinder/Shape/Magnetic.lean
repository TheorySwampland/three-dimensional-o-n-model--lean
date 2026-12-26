module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Length
import Mathlib.Tactic

/-! At positive field the longitudinal mean is nonnegative, and its square differs from the squared length by the explicit susceptibility terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]
variable {a b : ℕ+ → ℝ}
open Excess (upper lower)
variable {δ : ℝ}
open Real
open PhaseDiagram (torusMean)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation (continuous_total)
open Cylinder.Typical (moment)

theorem magnetic_nonneg (L : ℕ+) (β : ℝ) (hN : 2 ≤ N.val) (hρ : 0 < ρ)
    (hm : 0 < m) (r : ℕ) [NeZero r] {t : ℝ} (ht : 0 < t) :
    0 ≤ magnetic N L β ρ m r t := by
  let i : Fin N := ⟨1,hN⟩
  have hi : i ≠ 0 := fun h => absurd (congrArg Fin.val h) (by simp [i])
  have hf := field_pos L hρ hm ht
  have he := transverse_square β (prismMap (r * L.val) L.val) hi hf
  have hu : 0 ≤ (∫ σ, total 0 σ ∂ensemble N L β ρ m r t) / field L ρ m t :=
    (integral_nonneg fun _ => sq_nonneg _).trans_eq he
  rw [le_div_iff₀ hf, zero_mul] at hu
  have hv : 0 ≤ velocity N L β ρ m r t :=
    mul_nonneg (div_nonneg hρ.le (by positivity)) hu
  rw [velocity_eq] at hv
  exact nonneg_of_mul_nonneg_right hv (mul_pos (drive_pos hρ hm r) (width_pos L))

theorem magnetic_algebra {q x v w y d t : ℝ} (hq : 0 < q) (hx : 0 < x) (ht : 0 < t)
    (he : (q * x)^2 * y = (q * x * v)^2 + w + 2*d*(q*x*v/t)) :
    (v + d/(q*(x*t)))^2 =
      y - (t^2*w/(x*t))/(q^2*(x*t)) + (d/(q*(x*t)))^2 := by
  field_simp at he ⊢
  linear_combination -t * he

theorem magnetic_square (N L : ℕ+) (β : ℝ) (hρ : 0 < ρ) (hm : 0 < m) (r : ℕ)
    [NeZero r] {t : ℝ} (ht : 0 < t) :
    (magnetic N L β ρ m r t + d N/(drive ρ m r*(L.val*t)))^2 =
      (∫ σ, ‖torusMean σ‖^2 ∂ensemble N L β ρ m r t) -
      (t^2*longitudinal N L β ρ m r t/(L.val*t))/(drive ρ m r ^ 2*(L.val*t)) +
        (d N/(drive ρ m r*(L.val*t)))^2 := by
  have h := radius_scaled N L β hρ hm r ht
  rw [velocity_eq] at h
  exact magnetic_algebra (drive_pos hρ hm r) (width_pos L) ht h

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
