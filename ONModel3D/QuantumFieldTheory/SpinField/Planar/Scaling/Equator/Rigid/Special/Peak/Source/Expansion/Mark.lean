module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Mask
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A projected scalar or point and the last, unmasked point
are treated by the same price rule. The last point uses a
larger absolute charge in exchange for leaving no guard. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource Pricing)
open Equator.Quiet.Profile.Price (Hole)
open Source.Insertion (point_bounded)

abbrev Family := (Point 2 → ℝ) → Observable

inductive Mark (F : Frame) {B : ℝ} (P : Pricing F.ν B) (r : ℝ) :
    Site → Family → ℝ → Prop where
  | cut (q : Hole) (h : F.Fits q r) :
      Mark F P r q.x (fun f => F.mask r q.x f q.value) (P.A * q.charge)
  | sensor (z : Site) :
      Mark F P r z (fun _ => F.point (F.position z)) (sensorPrice F (P.L+1))

variable {F : Frame} {f g : Point 2 → ℝ} {B M N C r s : ℝ} {P : Pricing F.ν B}
    {Y Z : Family} {p z : Site} {q b : Hole}

theorem Mark.nonneg (hy : Mark F P r p Y N) (hρ : 0 < F.ρ) : 0 ≤ N := by
  cases hy with
  | cut q _ => exact mul_nonneg P.wall.pos.le q.charge_nonneg
  | sensor =>
    exact mul_nonneg (inv_nonneg.mpr (pow_pos hρ _).le)
      (add_nonneg P.sensor.positive.le one_pos.le)

theorem Mark.bounded (hy : Mark F P r p Y N) (hρ : 0 < F.ρ) (hf : CompactSource f) :
    IsBoundedObservable (Y f) := by
  cases hy with
  | cut q _ =>
    have hk := hf.removed F r q.x
    exact q.bounded.translate q.x |>.mul
      (Frame.covered_weight hρ ⟨hk.integrable.neg,hk.compact.neg⟩)
  | sensor => exact point_bounded hρ _

theorem sensor_direct (hr : F.Ready P r) (z : Site) :
    Direct F B (F.region z r) (F.point (F.position z)) (sensorPrice F (P.L+1)) := by
  have hs := sensor hr z
  have hb : sensorPrice F P.L ≤ sensorPrice F (P.L+1) :=
    mul_le_mul_of_nonneg_left (lt_add_one _).le (inv_nonneg.mpr (pow_pos hr.smooth _).le)
  exact ⟨hs.pos.trans hb,hs.bounded,hs.support,fun hf D hd => (hs.bound hf D hd).trans hb⟩

theorem Mark.single (hy : Mark F P r p Y N) (hr : F.Ready P r) (h : Segment F f g B M) :
    Series (N*M+N*M) (fun t => raw F (affine f g t) (Y (affine f g t))) := by
  cases hy with
  | cut q hq =>
    have ht := single_test (h.blank r q.x) P.wall (Direct.one F B)
      (avoids hq hr.positive _ _) (by simp)
    rw [mul_one,mul_one] at ht
    refine (ht.series h.smooth (h.blank _ _).base (h.blank _ _).direction
      (q.bounded.translate q.x)).congr fun t _ => ?_
    rw [affine_blank,remove h.smooth (compact h.base h.direction t)]
  | sensor =>
    exact (direct_test h P.wall (sensor_direct hr p)).series h.smooth h.base h.direction
      (point_bounded h.smooth _)

theorem mixed (h : Segment F f g B M) (hr : F.Ready P r) (hs : F.Ready P s)
    (hq : F.Fits q r) (hd : 10*(r+s) ≤ dist (F.position q.x) (F.position z)) :
    let L := P.A * q.charge * sensorPrice F (P.L+1)
    Series (L*M + L*M) (fun t => raw F (affine f g t)
      (F.mask r q.x (affine f g t) q.value * F.point (F.position z))) := by
  intro L
  have h₁ := hs.large.trans
    (mul_le_mul_of_nonneg_right (hs.radius.trans hs.room) (exp_pos _).le)
  have ht := single_test (h.blank r q.x) P.wall (sensor_direct hs z)
    (avoids hq hr.positive _ _) (apart hq h.smooth hd h₁ hr.positive)
  refine (ht.series h.smooth (h.blank _ _).base (h.blank _ _).direction
    ((q.bounded.translate q.x).mul (point_bounded h.smooth _))).congr fun t _ => ?_
  rw [affine_blank,remove_left h.smooth (compact h.base h.direction t)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Expansion
end
