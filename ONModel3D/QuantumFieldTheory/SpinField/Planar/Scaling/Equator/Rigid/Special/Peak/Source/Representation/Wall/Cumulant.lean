module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Product
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Regroup the connected third moment so that the separated insertion appears only in the outer covariance. -/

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

open Source.Insertion (cov cum)
variable {X Y Z : Observable} {J C M E H D : ℝ} {p : Point 2}

def budget (D M H E : ℝ) := D*H*M + D*M*M*E + M*(D*E*M)

theorem cumulant (hp : F.Pairing f z width width D)
    (hx : Paid (F.region 0 width) (F.site f) X M)
    (hy : Paid (F.region z width) (F.site f) Y M)
    (hz : Paid (F.region 0 width) (F.site f) Z (E * r^(-(13/4:ℝ))))
    (hh : Paid (F.region 0 width) (F.site f) (X * Z) (H * r^(-(13/4:ℝ)))) :
    |cum F f X Y Z| ≤ budget D M H E * r^(-(13/4:ℝ)) := by
  have h₁ := hp.cov hh hy
  have h₂ := mul_le_mul (hp.cov hx hy)
    (Frame.paid_mean hp.free hp.smooth hp.compact hp.nonneg hz) (abs_nonneg _)
    ((abs_nonneg _).trans (hp.cov hx hy))
  have h₃ := mul_le_mul (Frame.paid_mean hp.free hp.smooth hp.compact hp.nonneg hx)
    (hp.cov hz hy) (abs_nonneg _) hx.nonneg
  have he : cum F f X Y Z = cov F f (X*Z) Y - cov F f X Y * F.mean f Z -
      F.mean f X * cov F f Z Y := by
    rw [cum,cov,cov,cov,cov,cov,cov,mul_right_comm X Y Z]
    ring
  rw [he]
  refine (abs_sub ..).trans ((add_le_add (abs_sub ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by unfold budget; ring)

theorem Room.point (h : Room F S n l r) (hs : Sensor F S.P C p)
    (hf : PositiveSource f B) (hw : 2*S.P.U*F.ρ ≤ μ S.T*r)
    (hx : ‖p‖ ≤ F.ρ) (hz : ‖F.position z‖ = r) :
    Paid (F.region 0 width) (F.site f) (F.point (p + F.position z))
      (pointFee S.P C * (μ S.T)^(-(3/4:ℝ)) * r^(-(13/4:ℝ))) := by
  have he := (sensor hs hx hw h.thin h.cubic hf z).2
  have hh : 0 ≤ pointFee S.P C :=
    add_nonneg hs.fee_pos.le (mul_nonneg S.P.wall.pos.le S.P.spin.positive.le)
  refine (he.mono (((RadiusBound.scale h.pos (μ_mem S.T).1.le (-(3/4:ℝ))).left hh).weaken
    h.mem (by norm_num : -(13/4:ℝ) ≤ -(3/4))).le).extend ?_
  rw [Frame.origin_region]
  intro w hw'
  have hh' := (F.moved_iff z w _).mp hw'
  have ht := norm_le_norm_sub_add (F.position w) (F.position z)
  rw [← dist_eq_norm,hz,F.position_norm] at ht
  have hv := mul_le_mul_of_nonneg_right ht (exp_pos F.t).le
  rw [div_mul_cancel₀ _ (exp_pos _).ne',add_mul] at hv
  refine Critical.mem_box_norm.mpr (le_trans ?_ (Nat.le_ceil _))
  have hu := mul_le_mul_of_nonneg_right h.le (exp_pos F.t).le
  unfold δ at hu
  linarith only [hh',hv,hu,h.resolve,Nat.ceil_lt_add_one
    (by have := h.lower; positivity : 0 ≤ 8*(μ S.T*r)*exp F.t),
    mul_le_mul_of_nonneg_right (h.order.trans h.upper) (exp_pos F.t).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
