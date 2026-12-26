module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity.Definition

/-! Real parts of phase quotients. The primary identity extends at the origin by total division, and the shifted identity is normalized only at a nonzero endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity

open Finset MeasureTheory Real
open Four.Stream (Graph Base Snapshot Profile Table)
open Rotation (turn snapshot rate U W)
open PhaseDiagram
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

def phase (z : ℂ) : Circle := (Normal.parts z).2

theorem polar (z : ℂ) : (‖z‖ : ℂ) * phase z = z := Normal.polar_parts z

theorem re_flip (a b : Circle) : XY.re (a / b) = XY.re (b / a) := by
  rw [← inv_div, XY.re, Circle.coe_inv_eq_conj, Complex.conj_re]
  rfl

theorem pair_re (z w : ℂ) :
    (w * conj z).re = ‖w‖ * ‖z‖ * XY.re (phase w / phase z) := by
  have he : (↑(‖w‖ * ‖z‖) : ℂ) * (↑(phase w / phase z) : ℂ) = w * conj z := by
    calc
      _ = (‖w‖ : ℂ) * phase w * conj ((‖z‖ : ℂ) * phase z) := by
        simp only [Complex.ofReal_mul, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
          map_mul, Complex.conj_ofReal]
        ring
      _ = _ := by rw [polar, polar]
  rw [XY.re, ← Complex.re_ofReal_mul, he]

theorem cross_eq (z w : ℂ) :
    Rotation.cross z w = ‖w‖ / ‖z‖ * XY.re (phase z / phase w) := by
  rw [Rotation.cross, pair_re, re_flip]
  by_cases h : ‖z‖ = 0
  · simp [h]
  field_simp

theorem unit_of_pos (z : ℂ) (hz : 0 < ‖z‖) :
    z / (‖z‖ : ℂ) = (phase z : ℂ) := by
  rw [div_eq_iff (by exact_mod_cast hz.ne'), mul_comm, polar]

theorem mixed_re (a c z : ℂ) (hz : 0 < ‖z‖) :
    (conj (z / (‖z‖ : ℂ)) * (a * conj c)).re =
      ‖a‖ * ‖c‖ * XY.re (phase a / (phase c * phase z)) := by
  have he : (↑(‖a‖ * ‖c‖) : ℂ) * (↑(phase a / (phase c * phase z)) : ℂ) =
      conj (phase z : ℂ) * (a * conj c) := by
    calc
      _ = conj (phase z : ℂ) * ((‖a‖ : ℂ) * phase a * conj ((‖c‖ : ℂ) * phase c)) := by
        simp only [Complex.ofReal_mul, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj,
          map_mul, Complex.conj_ofReal]
        ring
      _ = _ := by rw [polar, polar]
  rw [unit_of_pos z hz, XY.re, ← Complex.re_ofReal_mul, he]

theorem primary_shift (a a' c z : Circle) :
    XY.re (a / a' / (a / (c*z))) = XY.re (a' / (c*z)) := by
  rw [div_div_div_cancel_left, re_flip]

theorem center_shift (a c c' z : Circle) :
    XY.re (c / c' * (a / (c*z))) = XY.re (a / (c'*z)) := by
  rw [div_mul_div_comm, mul_left_comm c' c, mul_div_mul_left_eq_div]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Velocity
end
