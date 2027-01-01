module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Join
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine the true magnetic sensor with either a corrected scalar or an uncorrected scalar already separated from the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Source
open Source.Representation.Wall
open Source.Expansion (Schedule)
open Equator.Quiet.Profile.Insertion.Frame (RadiusBound)
open Equator.Quiet.Profile.Count (inner)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}
    {F : Frame} {S : Schedule F.ν B} {n : ℕ} {a l q x r : ℝ}
    {f ω : Point 2 → ℝ} {z : Site}


variable {J C E : ℝ} {p : Point 2}


namespace Cube

def cost (S : Schedule ν B) (C J E L : ℝ) :=
  J * L * (pointFee S.P C * (μ S.T)^(-(3/4:ℝ))) +
    J * (S.P.A * scalar S) * (spinFee S.P C * μ S.T) + joined S E

theorem paid (h : Source.Representation.Wall.Room F S n l r) (hp : Shield.Packing J n)
    (hl : F.Ready S.P l) (h₀ : Cloud.Slice F S.C a q x l) (hq' : q ≤ 1/4) (hv' : r^(-q) ≤ E)
    (hf : PositiveSource f B) {Y : Observable} {L W : ℝ}
    (hE : Paid (F.region 0 (δ*r)) (F.site f) (Y - mask F (μ S.T*r) f) W)
    (he : RadiusBound r (L*a) (-(3/4+1/4)) W)
    (hs : Sensor F S.P C p) (hw : 2*S.P.U*F.ρ ≤ μ S.T*r)
    (hx : ‖p‖ ≤ F.ρ) (hz : ‖F.position z‖ = r) :
    Paid (F.region 0 width) (F.site f)
      (Y * F.point (p + F.position z))
      (cost S C J E L * a * r^(-(3:ℝ))) := by
  obtain ⟨hA,ha⟩ := h.scalar hl h₀ hq' hf
  obtain ⟨hd,hm⟩ := sensor hs hx hw h.thin h.cubic hf z
  have h₁ := h.combine hp hz hl hf hE hm
  have h₂ := h.combine hp hz hl hf hA hd
  have h₃ := join h hl h₀ hq' hv' hf hz
  have hP : 0 ≤ pointFee S.P C :=
    add_nonneg hs.fee_pos.le (mul_nonneg S.P.wall.pos.le S.P.spin.positive.le)
  have hD : 0 ≤ spinFee S.P C :=
    add_nonneg hs.fee_pos.le (mul_nonneg (mul_nonneg two_pos.le S.P.wall.pos.le)
      S.P.spin.positive.le)
  have e₁ := ((he.left hp.pos.le).mul
    ((RadiusBound.scale h.pos (μ_mem S.T).1.le (-(3/4:ℝ))).left hP) h.pos).weaken
      h.mem (by norm_num : -(3:ℝ) ≤ -(3/4+1/4)+ -(3/4))
  have hv : RadiusBound r (spinFee S.P C * μ S.T) 1 (spinFee S.P C * (μ S.T*r)) :=
    ⟨mul_nonneg hD h.lower.le,by rw [rpow_one,mul_assoc]⟩
  have e₂ := ((ha.left hp.pos.le).mul hv h.pos).weaken h.mem
    (by norm_num : -(3:ℝ) ≤ -(3+1/4)+1)
  have hg := (h₁.add h₂).add h₃
  rw [model,sub_mul,mul_sub,sub_add_sub_cancel,sub_add_cancel] at hg
  exact hg.mono ((add_le_add (e₁.add e₂).le le_rfl).trans_eq (by unfold cost; ring))
end Cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
