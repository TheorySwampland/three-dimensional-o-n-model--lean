module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Cumulant
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform cost of a single arbitrary off-grid test at positive distance from the first endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Expansion (Schedule)
open Equator.Quiet.Profile.Insertion.Frame (RadiusBound)
open Equator.Quiet.Profile.Count (inner)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    {F : Frame} {S : Schedule F.ν B} {n : ℕ} {a l q x r : ℝ}
    {f ω : Point 2 → ℝ} {z : Site}

open Source.Insertion (cum)
variable {C J M D : ℝ} {p : Point 2} {w : Site}

def quote (S : Schedule ν B) (C J D M : ℝ) :=
  |budget D M (total S C J) (pointFee S.P C * (μ S.T)^(-(3/4:ℝ)))| * 2^(13/4:ℝ)

theorem quote_nonneg (S : Schedule ν B) (C J D M : ℝ) :
    0 ≤ quote S C J D M := by unfold quote; positivity

def reading (F : Frame) (a l : ℝ) (w : Site) (f ω : Point 2 → ℝ) (p : Point 2) :=
  cum F f (Cloud.leg F a l 0 f ω) (Cloud.leg F a l w f ω) (F.point p)

theorem Room.quote (h : Room F S n l r) (hp : Shield.Packing J n)
    (hl : F.Ready S.P l) (h₀ : Cloud.Slice F S.C a q x l) (hq : q ≤ S.σ/2) (hq' : q ≤ 1/4)
    (hf : PositiveSource f B) (hh : Cloud.Regular f 0 S.σ S.H (μ S.T*r))
    (hc : |F.correction 1 0 ω/a| ≤ S.D)
    (hs : Sensor F S.P C (p - F.position z)) (hw : 2*S.P.U*F.ρ ≤ μ S.T*r)
    (hx : ‖p - F.position z‖ ≤ F.ρ) (hz : ‖F.position z‖ = r)
    (hr : ‖p‖ ≤ 2*r) (hv : 0 < ‖p‖)
    (hd : F.Pairing f w width width D)
    (h₁ : Paid (F.region 0 width) (F.site f) (Cloud.leg F a l 0 f ω) M)
    (h₂ : Paid (F.region w width) (F.site f) (Cloud.leg F a l w f ω) M) :
    |reading F a l w f ω p| ≤ Wall.quote S C J D M * ‖p‖^(-(13/4:ℝ)) := by
  have he := cumulant hd h₁ h₂ (h.point hs hf hw hx hz)
    (h.product hp hl h₀ hq hq' hf hh hc hs hw hx hz)
  rw [sub_add_cancel] at he
  refine he.trans (le_trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (Real.rpow_nonneg h.pos.le _)) ?_)
  rw [Wall.quote,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Real.rpow_le_rpow_of_nonpos (half_pos hv)
    (by linarith only [hr] : ‖p‖/2 ≤ r) (by norm_num : -(13/4:ℝ) ≤ 0)).trans_eq ?_
  rw [Real.div_rpow hv.le (by norm_num),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
