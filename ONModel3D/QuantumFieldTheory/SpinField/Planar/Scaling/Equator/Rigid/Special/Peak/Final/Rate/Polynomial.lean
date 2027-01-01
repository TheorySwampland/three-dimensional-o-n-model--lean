module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Boundary.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Allowance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Isolate every factor which depends solely on the
logarithmic width of the annulus. These factors are bounded
before the two smallest response rates are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Rate

open Final.Boundary

variable {B J₀ K m n R h G C A ε L J κ M : ℝ}

def scaleFactor (E : ℝ) :=
  Final.Boundary.weight E * ((2*E)^3 * volume.real (Metric.closedBall (0:Point 2) 1))

def bulk (E : ℝ) := scaleFactor E * (3*E^2)

def edge (B J₀ K E : ℝ) :=
  scaleFactor E * (2*shellCost B E (J₀*E) + shellCost B E (250*E^2)) * (K*E)

theorem bulk_growth : Moderate bulk := by
  unfold bulk scaleFactor Final.Boundary.weight
  repeat' first
    | exact Moderate.variable_price
    | apply Moderate.mul
    | apply Moderate.pow
    | apply Moderate.constant; positivity

theorem edge_growth (hb : 1 ≤ B) (hj : 1 ≤ J₀) (hk : 1 ≤ K) :
    Moderate (edge B J₀ K) := by
  have hb' := zero_le_one.trans hb
  have hj' := zero_le_one.trans hj
  have hk' := zero_le_one.trans hk
  unfold edge scaleFactor Final.Boundary.weight shellCost Optics.amplitude Optics.cost
  repeat' first
    | exact Moderate.variable_price
    | apply Moderate.add
    | apply Moderate.mul
    | apply Moderate.pow
    | apply Moderate.constant; positivity

theorem optical_growth (hb : 1 ≤ B) :
    Moderate (Optics.variation B) := by
  have hp := zero_le_one.trans hb
  unfold Optics.variation Optics.amplitude Optics.cost
  repeat' first
    | exact Moderate.variable_price
    | apply Moderate.add
    | apply Moderate.mul
    | apply Moderate.pow
    | apply Moderate.constant; positivity

theorem separate (hb : 1 ≤ B) (hj : 1 ≤ J₀) (hk : 1 ≤ K) (hg : 0 ≤ G)
    (hr : 0 ≤ R) (he : 0 ≤ ε) (hn : n ≤ m) :
    Final.Boundary.full B (exp m) R G J₀ (cost K (exp m) h) ε n C A h ≤
      bulk (exp m) * ε +
      edge B J₀ K (exp m) * G * h⁻¹^4 * R^(-(1/4:ℝ)) + 2*(Approx.loss C*A^7*√h) := by
  have hb' := zero_le_one.trans hb
  have hj' := zero_le_one.trans hj
  have hk' := zero_le_one.trans hk
  have hp : 0 ≤ payment B (exp m) R G J₀ (cost K (exp m) h) ε := by
    unfold payment Final.Boundary.weight delay Final.Boundary.residual shellCost Optics.amplitude Optics.cost cost
    positivity
  unfold Final.Boundary.full
  refine add_le_add ?_ le_rfl
  have hm := exp_le_exp.mpr hn
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left hm zero_le_two) 3) (measureReal_nonneg
        (μ := volume) (s := Metric.closedBall (0:Point 2) 1))) hp).trans_eq ?_
  unfold bulk edge scaleFactor payment delay Final.Boundary.residual cost
  ring

end Rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
