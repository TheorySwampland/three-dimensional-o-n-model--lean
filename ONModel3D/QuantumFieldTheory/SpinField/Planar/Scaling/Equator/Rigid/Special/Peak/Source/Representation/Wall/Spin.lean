module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Point.Spin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moving one spin to its actual lattice site costs one magnetic leg at the outer prediction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Equator.Quiet.Profile.Count (inner)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {n R : ℕ} {z : Site}

def rate (E : Count.Estimate ν) := E.B * (1 + E.B)

theorem rate_pos (E : Count.Estimate ν) : 0 < rate E := by
  have := E.positive
  unfold rate
  positivity

theorem spin_bound (E : Count.Estimate ν) (hn : 1 ≤ n) (hR : E.c*(4096*n) ≤ R)
    (hx : IsScalarProbe X) (hs : DependsOn X (box n : Set Site)) (hz : -z ∈ Count.annulus n) :
    prediction (X * shift z (spin 0)) R ≤ rate E * prediction X n * leg ν R := by
  let w := fun y : Site => if y = -z then (1:ℝ) else 0
  let b := Count.beta ν (Count.layer n w X)
  have hc : Count.charge n w X = prediction X n := by
    simp [Count.charge,w,abs_ite,ite_mul,hz]
  have ho : Count.opposite n w X 0 = X * shift z (spin 0) := by
    simp [Count.opposite,w,ite_smul,hz]
  have hb : |b| ≤ E.B * prediction X n := by
    rw [← hc]
    exact (E.direct w hn hx hs).bound
  have h₁ := E.exchange w hn hR hx hs 0
  rw [ho,hc] at h₁
  have hr : 4096*n ≤ R := le_trans (Nat.le_mul_of_pos_left _ (by have := E.size; omega)) hR
  have h₂ := Selection.Observation.Estimate.Single.gain_le_one E.test.gain (by omega) hr
  have hu : 0 ≤ leg ν R := Real.sqrt_nonneg _
  have he := E.positive
  have hd := prediction_nonneg X n
  have h₃ := h₁.trans (mul_le_of_le_one_right (by positivity) h₂)
  have h₄ := mul_le_mul hb (E.predict R (by omega) 0) (prediction_nonneg ..) (by positivity)
  have h₅ : IsBoundedObservable (b • spin 0) := (coordinate_bounded 0 0).smul b
  have h₆ := prediction_add_le ((hx.bounded.mul ((coordinate_bounded 0 0).translate z)).sub h₅) h₅ R
  rw [sub_add_cancel,prediction_smul] at h₆
  exact h₆.trans ((add_le_add h₃ h₄).trans_eq (by unfold rate; ring))

def unit (T : Rate ν) := rate T.E * (T.K * 64^(3/4:ℝ))

theorem unit_pos (T : Rate ν) : 0 < unit T :=
  mul_pos (rate_pos _) (mul_pos T.positive (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
