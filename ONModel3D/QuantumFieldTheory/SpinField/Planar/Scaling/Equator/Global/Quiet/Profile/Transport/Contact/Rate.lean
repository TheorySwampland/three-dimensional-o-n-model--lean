module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Count the full powers of the inverse radius. The
residual rate and the report gain absorb these losses
uniformly over every admissible intermediate hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Observation.Estimate.Discrete.Common
open Displacement (step)
open Response (mesh mesh_val)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open OrderedPhase.Wick (axisDerivative)
open Insertion (Frame)
open Rigid.Special.WallFilter
open Real (exp)

variable {F : Frame} {n : ℕ} {i : Fin 3} {u K : ℝ} {U : Raw}
open Rigid.Special.Source.Flux (layer_price)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
variable {r : ℕ} {P C H B e : ℝ} {X Y : Observable} {s : Stream i}
open Insertion (Located SensorWall)
open Rigid.Special.Source.Insertion (point_bounded)
open Equator.Peak.Wall (terminal)
open Selection.Speed (error)
open Real
open Filter
variable {ξ L M d J : ℝ} {x : Point 2} {ν : Grid.Law} {V : ℝ → Raw}
variable {b y N : ℝ}

theorem Time.tensor (h : Time F u ξ b y) (hA : Aligned F u n) (hK : 0 < K) :
    tensorCost F n K ≤ 4*K*exp (2*y-F.t) := by
  have hr := ratio_pos (spacing F.t) n
  have hp := h.positive
  have hq : (ratio (spacing F.t) n)⁻¹ ≤ 2*exp y := by
    rw [inv_eq_one_div]
    refine (one_div_le_one_div_of_le (by positivity) hA.length.1).trans ?_
    rw [one_div,inv_div]
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h.inverse (by norm_num : (0:ℝ) ≤ 2)
  have hn := hA.index
  have he : (n:ℝ)⁻¹ ≤ 2*exp y * exp (-F.t) := by
    rw [← ratio_exp hn F.t,mul_inv,exp_neg]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  refine (mul_le_mul hq (mul_le_mul_of_nonneg_left he hK.le)
    (by positivity : 0 ≤ K*(n:ℝ)⁻¹) (by positivity)).trans_eq ?_
  rw [show 2*y-F.t = y+y + -F.t by ring,exp_add,exp_add]
  ring

def price (C K J P H B : ℝ) :=
  J + (9 * (C^2 * (Count.volumeCost * (4*K) * P) * B) +
    3 * (C^2 * (Count.volumeCost * (K+1) * H) * B))

theorem price_pos (hK : 0 < K) (hJ : 0 < J) (hP : 0 < P) (hH : 0 < H) (hB : 0 < B)
    (C : ℝ) : 0 < price C K J P H B := by
  have := Count.volumeCost_pos
  unfold price
  positivity

theorem Time.price_le (h : Time F u ξ b y) (hA : Aligned F u n)
    (hK : 0 < K) (hJ : 0 < J) (hP : 0 < P) (hH : 0 < H) (hB : 0 < B)
    (C : ℝ) :
    J * F.ρ⁻¹^11 * error ξ F.t^((4:ℕ):ℝ) +
      fluxPrice F n C K (P*exp y) (H*exp (-b)) (B*exp y) ≤
      price C K J P H B * exp (-(b/2)) := by
  have := Count.volumeCost_pos
  have h₁ : F.ρ⁻¹^11 * error ξ F.t^((4:ℕ):ℝ) ≤ exp (-(b/2)) := by
    rw [h.width,← exp_natCast_mul,← exp_neg,error,Real.rpow_natCast,← exp_natCast_mul,← exp_natCast_mul,
      ← exp_add,exp_le_exp]
    push_cast
    linarith only [h.margin,h.report,h.growth]
  have h₂ : exp (2*y-F.t)*exp y*exp y ≤ exp (-(b/2)) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [h.margin,h.report,h.time,h.growth]
  have h₃ : exp (-b)*exp y ≤ exp (-(b/2)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [h.margin,h.growth]
  rw [price,fluxPrice,add_mul,add_mul,mul_assoc J]
  refine add_le_add (mul_le_mul_of_nonneg_left h₁ hJ.le) (add_le_add ?_ ?_)
  · refine le_trans (b := 9 * (C^2 * (Count.volumeCost * (4*K*exp (2*y-F.t)) *
      (P*exp y)) * (B*exp y))) ?_ ?_
    · have ht := h.tensor hA hK
      gcongr
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂ (by positivity :
      0 ≤ 9 * (C^2 * (Count.volumeCost * (4*K) * P) * B)))
    ring
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₃ (by positivity :
    0 ≤ 3 * (C^2 * (Count.volumeCost * (K+1) * H) * B)))
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
