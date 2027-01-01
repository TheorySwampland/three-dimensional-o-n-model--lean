module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the bare spin and the common field increment at their own scales before estimating the join. -/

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

def magnetic (T : Rate ν) := T.E.B * (T.K * 64^(3/4:ℝ))

theorem bare (T : Rate F.ν) (ht : 0 ≤ F.t) {b : ℝ}
    (hb : b ∈ Ioc (0:ℝ) 1) (hr : 128 ≤ b*exp F.t) :
    prediction F.bare (inner (exp F.t) b) ≤ magnetic T * b^(-(3/4:ℝ)) := by
  have ha := amp_pos F.ν F.t
  rw [Frame.bare,prediction_smul,abs_of_pos (inv_pos.mpr ha)]
  have h₁ := T.E.predict _ (Count.inner_bounds hr).1 0
  have h₂ := T.inner_leg ht hb hr
  refine (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr ha).le).trans ?_
  convert mul_le_mul_of_nonneg_left h₂ T.E.positive.le using 1 <;>
    simp only [magnetic,div_eq_mul_inv] <;> ring

theorem Room.bare (h : Room F S n l r) (hl : F.Ready S.P l) :
    RadiusBound r (S.P.A * (magnetic S.T * (μ S.T)^(-(3/4:ℝ)))) (-(3/4:ℝ))
      (S.P.A * prediction F.bare (inner (exp F.t) (μ S.T*r))) := by
  have hb := Wall.bare S.T hl.time ⟨h.lower,(h.le.trans h.within).trans h.mem.2⟩ h.resolve
  have hm : 0 ≤ magnetic S.T := mul_nonneg S.T.E.positive.le (mul_nonneg S.T.positive.le
    (by positivity))
  exact (((RadiusBound.scale h.pos (μ_mem S.T).1.le (-(3/4:ℝ))).left hm).of_le
    (prediction_nonneg ..) hb).left S.P.wall.pos.le

def passage (S : Schedule ν B) := (8*S.T.margin)^(9/4:ℝ)*S.P.C

theorem Room.expense (h : Room F S n l r) :
    RadiusBound r (passage S) (9/4) (Equator.Quiet.Profile.Insertion.expense (8*(S.T.margin*r))*S.P.C) := by
  have he : 0 ≤ 8*S.T.margin := by linarith only [S.T.margin_ge]
  rw [← mul_assoc]
  exact (RadiusBound.scale h.pos he _).right S.P.field.positive.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
