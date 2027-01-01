module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The signed product of the corrected scalar with the actual magnetic point is paid before it meets the other insertion. -/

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

variable {J C : ℝ} {p : Point 2}

def total (S : Schedule ν B) (C J : ℝ) :=
  J * restoring S * (pointFee S.P C * (μ S.T)^(-(3/4:ℝ))) +
    J * (S.P.A * scalar S) * (spinFee S.P C * μ S.T) + joinFee S

theorem Room.combine (h : Room F S n l r) (hp : Shield.Packing J n)
    (hz : ‖F.position z‖ = r) (hl : F.Ready S.P l) (hf : PositiveSource f B)
    {X Y : Observable} {M H : ℝ}
    (hx : Paid (F.region 0 (δ*r)) (F.site f) X M)
    (hy : Paid (F.region z (μ S.T*r)) (F.site f) Y H) :
    Paid (F.region 0 width) (F.site f) (X*Y) (J*M*H) := by
  have hd := h.resolve.trans (mul_le_mul_of_nonneg_right h.le (exp_pos F.t).le)
  have hs : 10^7*(δ*r) ≤ r := by unfold δ; linarith only
  exact (Wall.combine hp (by linarith only [hd]) (mul_pos δ_mem.1 h.pos)
    h.threshold hs hz (Frame.site_nonneg hl.smooth hf.nonneg) hx
    (hy.extend (F.region_mono z h.le))).extend (F.region_mono 0 (h.order.trans h.upper))

theorem Room.product (h : Room F S n l r) (hp : Shield.Packing J n)
    (hl : F.Ready S.P l) (h₀ : Cloud.Slice F S.C a q x l) (hq : q ≤ S.σ/2) (hq' : q ≤ 1/4)
    (hf : PositiveSource f B) (hh : Cloud.Regular f 0 S.σ S.H (μ S.T*r))
    (hc : |F.correction 1 0 ω/a| ≤ S.D)
    (hs : Sensor F S.P C p) (hw : 2*S.P.U*F.ρ ≤ μ S.T*r)
    (hx : ‖p‖ ≤ F.ρ) (hz : ‖F.position z‖ = r) :
    Paid (F.region 0 width) (F.site f)
      (Cloud.leg F a l 0 f ω * F.point (p + F.position z))
      (total S C J * r^(-(13/4:ℝ))) := by
  obtain ⟨E,hE,he⟩ := h.restore hl h₀ hq hq' hf hh hc
  obtain ⟨hA,ha⟩ := h.scalar hl h₀ hq' hf
  obtain ⟨hd,hm⟩ := sensor hs hx hw h.thin h.cubic hf z
  have h₁ := h.combine hp hz hl hf hE hm
  have h₂ := h.combine hp hz hl hf hA hd
  have h₃ := h.join hl h₀ hq' hf hz
  have hP : 0 ≤ pointFee S.P C :=
    add_nonneg hs.fee_pos.le (mul_nonneg S.P.wall.pos.le S.P.spin.positive.le)
  have hD : 0 ≤ spinFee S.P C :=
    add_nonneg hs.fee_pos.le (mul_nonneg (mul_nonneg two_pos.le S.P.wall.pos.le)
      S.P.spin.positive.le)
  have e₁ := ((he.left hp.pos.le).mul
    ((RadiusBound.scale h.pos (μ_mem S.T).1.le (-(3/4:ℝ))).left hP) h.pos).weaken
      h.mem (by norm_num : -(13/4:ℝ) ≤ -(3/4+1/4)+ -(3/4))
  have hv : RadiusBound r (spinFee S.P C * μ S.T) 1 (spinFee S.P C * (μ S.T*r)) :=
    ⟨mul_nonneg hD h.lower.le,by rw [rpow_one,mul_assoc]⟩
  have e₂ := ((ha.left hp.pos.le).mul hv h.pos).weaken h.mem
    (by norm_num : -(13/4:ℝ) ≤ -(3+1/4)+1)
  have hg := (h₁.add h₂).add h₃
  rw [model,sub_mul,mul_sub,sub_add_sub_cancel,sub_add_cancel] at hg
  rw [Cloud.leg,smul_mul_assoc]
  refine (hg.smul _).mono ?_
  rw [abs_of_pos (inv_pos.mpr h₀.size)]
  refine (mul_le_mul_of_nonneg_left (add_le_add (e₁.add e₂).le le_rfl)
    (inv_pos.mpr h₀.size).le).trans_eq ?_
  unfold total
  have := h₀.size
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
