module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Carried
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The auxiliary spherical chord is independent of the location
along the motion. The cubic density at the moving probe accounts
for the inverse volume of a carried test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def movingGate (s ε : ℝ) (L : Point 2 → ℝ) (w : Point 2) :=
  smoothTransition (s * radius w ^ 2 / (exp (L 0) * exp (L w)) / ε - 1)

def probeFactor (t s : ℝ) (x : Point 2) (u : ℝ) :=
  (multiplier t s x u (atPoint s x))⁻¹ ^ 3

variable {s u : ℝ} {x z : Point 2}

theorem exp_length_zero (t : ℝ) (hs : 0 < s) (x : Point 2) (u : ℝ) :
    exp (lengthLog t s x u 0) = exp (shiftTime t s x) := by
  have h := exp_scaled_length t hs x 0 u
  simpa [movingLength_eq, denominator, quadratic, radius] using h

theorem movingGate_at (t ε : ℝ) (hs : 0 < s) (h : 0 < denominator (atPoint s x) z u) :
    movingGate s ε (lengthLog t s x u) (mapped t s x u z) = Cap.outside ε z := by
  have ha := chartScale_pos t hs x
  have he : s * chartScale t s x ^ 2 = exp (shiftTime t s x)^2 := by
    rw [chartScale, div_pow, Real.sq_sqrt hs.le]
    field_simp
  rw [movingGate, mapped, exp_length_zero t hs, exp_scaled_length t hs,
    Stress.Geometry.radius_smul ha.le, mul_pow, ← mul_assoc s, he,
    ← mul_assoc (exp (shiftTime t s x)), ← pow_two,
    mul_div_mul_left _ _ (pow_ne_zero 2 (exp_pos _).ne'), moving_chord h]
  rfl

theorem probe_normalization (t : ℝ) (hs : 0 < s) (x : Point 2) (hu : 0 ≤ u) :
    exp (6*t) * J s x u ^ 6 * probeFactor t s x u *
        chartScale t s x ^ 3 * (chartScale t s x ^ 6)⁻¹ = s ^ 3 := by
  have ha := chartScale_pos t hs x
  have hq := Q_nonneg hs.le x
  have hd : 0 < 1 + u * Q s x := by positivity
  have he : exp (6 * shiftTime t s x) = chartScale t s x ^ 6 * s ^ 3 := by
    rw [Real.exp_ofNat_mul, chartScale, div_pow, show (6 : ℕ) = 2 * 3 by decide,
      pow_mul (√s), Real.sq_sqrt hs.le]
    field_simp
  rw [← moving_jacobian t hs, he, moving_denominator t hs, probeFactor, multiplier,
    denominator_self, quadratic_atPoint hs.le]
  field_simp

theorem integral_chart {a : ℝ} (ha : 0 < a) (q : Point 2) (u : ℝ)
    {f g : Point 2 → ℝ}
    (h : ∀ z, 0 < denominator q z u →
      f (a • path q z u) = denominator q z u ^ 3 * ((a ^ 6)⁻¹ * g z)) :
    (∫ w, f w) = a^3 * ((a^6)⁻¹ * ∫ z, g z) := by
  have hi : (∫ w, f w) = a^3 * (∫ w, f (a • w)) := by
    have hh := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Point 2))
      (fun w => f (a • w)) ha.le
    simpa only [smul_inv_smul₀ ha.ne', show Module.finrank ℝ (Point 2) = 3 by simp [Point],
      smul_eq_mul] using hh
  rw [hi, integral_cubic q u (f := fun w => f (a • w)) (g := fun z => (a^6)⁻¹ * g z) h,
    integral_const_mul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
