module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Longitudinal
import Mathlib.Tactic

/-! The relative pressure has second derivative equal to the difference of the two susceptibility errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation
  (fieldLaw fieldFactor total)
open FixedCenter.Large (prismMap)

variable {N L : ℕ+} {β ρ m : ℝ} {r : ℕ} [NeZero r]

theorem logAt_deriv (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :
    HasDerivAt (logAt N L β ρ m r) (velocity N L β ρ m r t) t := by
  have h := factor_deriv (0 : Fin N) β (prismMap (r * L.val) L.val) (field L ρ m t)
  exact ((h.comp t (field_deriv L ρ m t)).const_add _).congr_deriv (mul_comm _ _)

theorem velocity_deriv (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :
    HasDerivAt (velocity N L β ρ m r) (longitudinal N L β ρ m r t) t := by
  have h := total_deriv (0 : Fin N) β (prismMap (r * L.val) L.val) (field L ρ m t)
  exact ((h.comp t (field_deriv L ρ m t)).const_mul (scaleField L ρ m)).congr_deriv
    (by unfold longitudinal ensemble; ring)

def speed (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  velocity N L β ρ m r t - r * velocity N L β ρ m 1 t -
    d N * (slope r t - r * slope 1 t)

def residual (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (t : ℝ) :=
  longitudinal N L β ρ m r t - d N * curvature r t

theorem defect_deriv (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] {t : ℝ} (ht : 0 < t) :
    HasDerivAt (defect N L β ρ m r) (speed N L β ρ m r t) t :=
  ((logAt_deriv N L β ρ m r t).fun_sub ((logAt_deriv N L β ρ m 1 t).const_mul (r:ℝ))).fun_sub
    (((thermal_deriv (NeZero.pos r) ht).fun_sub ((thermal_deriv Nat.one_pos ht).const_mul (r:ℝ))).const_mul
      (d N))

theorem speed_deriv (N L : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] {t : ℝ} (ht : 0 < t) :
    HasDerivAt (speed N L β ρ m r) (residual N L β ρ m r t - r * residual N L β ρ m 1 t) t := by
  have hh := ((velocity_deriv N L β ρ m r t).fun_sub
    ((velocity_deriv N L β ρ m 1 t).const_mul (r : ℝ))).fun_sub
    ((contrast_deriv (NeZero.pos r) ht).const_mul (d N))
  exact hh.congr_deriv (by unfold residual; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
