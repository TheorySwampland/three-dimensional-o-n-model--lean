module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Contact.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Common logarithmic scale for the hole, the residual,
and the off-grid magnetic observation point. -/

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

structure Time (F : Frame) (u ξ b y : ℝ) : Prop where
  growth : 0 ≤ y
  margin : 16*y ≤ b
  report : b ≤ F.t^ξ
  time : 2*F.t^ξ ≤ F.t
  width : F.ρ = exp (-y)^2
  hole : exp (-y) ≤ u
  upper : u ≤ 1

theorem Time.positive (h : Time F u ξ b y) : 0 < u := (exp_pos _).trans_le h.hole

theorem Time.smooth (h : Time F u ξ b y) : 0 < F.ρ := by
  rw [h.width]
  positivity

theorem Time.small (h : Time F u ξ b y) : F.ρ ≤ 1 := by
  rw [h.width]
  exact pow_le_one₀ (exp_pos _).le (h.hole.trans h.upper)

theorem Time.lattice (h : Time F u ξ b y) : exp (-F.t) ≤ F.ρ := by
  rw [h.width,← Real.exp_natCast_mul,exp_le_exp,Nat.cast_ofNat]
  linarith only [h.margin,h.report,h.time,h.growth]

theorem Time.near (h : Time F u ξ b y) (hl : 131072 ≤ exp y) (hx : ‖x‖ ≤ F.ρ) :
    F.ρ + ‖x-halfStep (spacing F.t)‖ ≤ u/32768 := by
  have hs : ‖halfStep (spacing F.t)‖ ≤ exp (-F.t) := by
    refine (pi_norm_le_iff_of_nonneg (exp_pos _).le).mpr fun i => ?_
    change ‖exp (-F.t) / 2‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    linarith only [exp_pos (-F.t)]
  have he : F.ρ * 131072 ≤ u := by
    refine (mul_le_mul_of_nonneg_left hl h.smooth.le).trans ?_
    rw [h.width,sq,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
    exact h.hole
  linarith only [he,hx,h.lattice,hs,norm_sub_le x (halfStep (spacing F.t)),h.smooth]

theorem Time.cover (h : Time F u ξ b y) (hl : 2*N ≤ exp y) : N*(2*F.ρ) ≤ u := by
  rw [show N*(2*F.ρ) = F.ρ*(2*N) by ring]
  refine (mul_le_mul_of_nonneg_left hl h.smooth.le).trans ?_
  rw [h.width,sq,mul_assoc,← exp_add,neg_add_cancel,exp_zero,mul_one]
  exact h.hole

theorem Time.log_hole (h : Time F u ξ b y) : |log u| ≤ F.t^ξ/2 := by
  rw [abs_of_nonpos (Real.log_nonpos h.positive.le h.upper)]
  have he := Real.log_le_log (Real.exp_pos _) h.hole
  rw [Real.log_exp] at he
  linarith only [he,h.margin,h.report,h.growth]

theorem aligned {F : Frame} (hu : 0 < u) (hm : 128 ≤ u*exp F.t) :
    Aligned F u (terminal (log u + F.t)) := by
  rw [terminal,exp_add,exp_log hu]
  exact ⟨hu,hm,Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩

theorem Time.inverse (h : Time F u ξ b y) : u⁻¹ ≤ exp y :=
  (inv_le_comm₀ h.positive (exp_pos _)).mpr (by rw [← exp_neg]; exact h.hole)

theorem Time.magnetic (h : Time F u ξ b y) : u^(-(3/4:ℝ)) ≤ exp y := by
  refine le_trans ?_ h.inverse
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_ge h.positive h.upper (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
