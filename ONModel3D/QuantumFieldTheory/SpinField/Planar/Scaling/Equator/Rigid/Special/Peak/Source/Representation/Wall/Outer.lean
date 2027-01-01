module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the jointly masked scalar and point leg to a fixed outer wall. -/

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

open Equator.Quiet.Profile.Count (inner)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {B r d : ℝ}
    {z : Site} {f : Point 2 → ℝ}

def cost (P : Pricing ν B) (T : Rate ν) (d : ℝ) :=
  (P.A + Frame.transferCost P.A P.C (3/4)) * unit T * d^(-(3/4:ℝ))

theorem cost_pos (P : Pricing ν B) (T : Rate ν) (hd : 0 < d) : 0 < cost P T d :=
  mul_pos (mul_pos (add_pos P.wall.pos (Frame.transferCost_pos P.wall.pos P.field.positive
    (by norm_num))) (unit_pos T)) (by positivity)

theorem outer (T : Rate F.ν) {P : Pricing F.ν B} (hr : 128 ≤ r*exp F.t)
    (hz : ‖F.position z‖ = r) (hx : IsScalarProbe F.A)
    (hs : DependsOn F.A (box (inner (exp F.t) r) : Set Site))
    (hp : F.Ready P (T.margin*r)) (hm : T.margin*r ≤ d) (hd : 8*d ≤ 1)
    (hf : PositiveSource f B) :
    Paid (F.region 0 d) (F.site f)
      (F.mask (T.margin*r) 0 f (site F z))
      (cost P T d * prediction F.A (inner (exp F.t) r)) := by
  have hd' := hp.positive.trans_le hm
  let Q := unit T * prediction F.A (inner (exp F.t) r) * d^(-(3/4:ℝ))
  have hQ : 0 ≤ Q := mul_nonneg
    (mul_nonneg (unit_pos _).le (prediction_nonneg ..)) (by positivity)
  have hu (u : ℝ) (h : u ∈ Icc (T.margin*r) d) :
      prediction (site F z) (inner (exp F.t) u) ≤ Q * (d/u)^(3/4:ℝ) := by
    have hu' := hp.positive.trans_le h.1
    refine (site_bound T hp.time hr hz hx hs ⟨hu',by linarith only [h.2,hd]⟩ h.1).trans_eq ?_
    rw [div_rpow hd'.le hu'.le,rpow_neg hu'.le]
    unfold Q
    rw [rpow_neg hd'.le]
    have he := rpow_pos_of_pos hd' (3/4:ℝ)
    field_simp
  have he := hp.paid_transfer hm hd hf (X := site F z) (hx.bounded.mul (F.bare_bounded.translate z))
    (site_support T hr hz hs) 0 (by constructor <;> norm_num) hQ hu
  rw [shift_zero] at he
  exact he.mono (le_of_eq (by unfold Q cost; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
