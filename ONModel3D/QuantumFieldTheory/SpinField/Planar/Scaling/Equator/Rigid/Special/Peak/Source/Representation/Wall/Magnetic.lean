module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Gradient.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Replace an off-grid probe by a masked bare spin. A cubic room condition on the microscopic radius leaves a full power of the aperture. -/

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

open Equator.Quiet.Profile.Transport
open Equator.Quiet.Profile.Transport.Gradient (Input)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {B C b : ℝ}
    {P : Pricing F.ν B} {x : Point 2} {f : Point 2 → ℝ}

def openFee (P : Pricing ν B) (C : ℝ) :=
  Gradient.fee P.A P.C (3/4) (2*P.U) C P.K

def spinFee (P : Pricing ν B) (C : ℝ) := openFee P C + 2*P.A*P.K

def pointFee (P : Pricing ν B) (C : ℝ) := openFee P C + P.A*P.K

abbrev Sensor (F : Frame) {B : ℝ} (P : Pricing F.ν B) (C : ℝ) (x : Point 2) :=
  Input F P (F.point x) 3 (3/4) (2*P.U) C P.K

private theorem fee_estimate (h : Sensor F P C x) (hb : b ∈ Ioc (0:ℝ) 1)
    (hρ : F.ρ ≤ b^3) :
    openFee P C * b^(9/4-3/4:ℝ) + P.A*(P.K*(2*F.ρ/b)*b^(-(3/4:ℝ))) ≤ spinFee P C*b := by
  have hu := hb.1
  have he : b^(9/4-3/4:ℝ) ≤ b := by
    exact rpow_le_self_of_le_one hu.le hb.2 (by norm_num)
  rw [spinFee,add_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left he h.fee_pos.le) ?_
  have hh : 2*F.ρ/b ≤ 2*b^2 := (div_le_iff₀ hu).mpr (by linarith only [hρ])
  have ht : b^(-(3/4:ℝ)) ≤ b⁻¹ :=
    (rpow_le_rpow_of_exponent_ge hu hb.2 (by norm_num : -(1:ℝ) ≤ -(3/4:ℝ))).trans_eq
      (by rw [rpow_neg hu.le,rpow_one])
  have hK := P.spin.positive
  have hA := P.wall.pos
  exact (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hh hK.le)
    ht (by positivity) (by positivity)) hA.le).trans_eq (by field_simp)

theorem sensor (h : Sensor F P C x) (hx : ‖x‖ ≤ F.ρ)
    (hr : 2*P.U*F.ρ ≤ b) (hs : 8*b ≤ 1)
    (hρ : F.ρ ≤ b^3) (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z b) (F.site f)
      (F.point (x + F.position z) - F.mask b z f (shift z F.bare)) (spinFee P C * b) ∧
    Paid (F.region z b) (F.site f) (F.point (x + F.position z))
      (pointFee P C * b^(-(3/4:ℝ))) := by
  rw [Frame.point_shift]
  refine ⟨?_,h.full hr hs hf z⟩
  have hp := h.ready
  have hb : b ∈ Ioc (0:ℝ) 1 := ⟨hp.positive.trans_le hr,by linarith only [hs]⟩
  have ht := P.spin.compare rfl hp.time hp.smooth (mul_pos two_pos hp.smooth)
    (by linarith only [hp.large]) hb (by linarith only [hr] : P.U*(2*F.ρ) ≤ b)
    (by linarith only [hx] : ‖x‖ + F.ρ ≤ 2*F.ρ)
  have he := hp.paid_terminal hr hs hf (h.bounded.sub F.bare_bounded)
    (fun _ _ e => congrArg₂ (· - ·) (h.localize e) ((F.bare_support _) e)) z
  have hu := he.mono (mul_le_mul_of_nonneg_left ht.2.1 P.wall.pos.le)
  rw [show shift z (F.point x - F.bare) = shift z (F.point x) - shift z F.bare from rfl,
    Frame.mask_sub] at hu
  exact ((h.opened hr hs hf z).trans hu).mono (fee_estimate h hb hρ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
