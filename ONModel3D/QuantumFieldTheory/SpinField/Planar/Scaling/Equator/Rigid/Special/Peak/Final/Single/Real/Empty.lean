module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Real.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For an aperture larger than the sensor comparison radius, erase its field first. A single annulus then pays for the change to the standard sensor comparison radius. -/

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

variable {u : ℝ}

def emptyFee (S : Schedule ν B) :=
  S.P.A*(64^4*S.C*(μ S.T/4)^(-(3+1/4:ℝ)))*((8*μ S.T)^(9/4:ℝ)*S.P.C)

theorem empty (h : Source.Representation.Wall.Room F S n l r) (hl : F.Ready S.P l)
    (h₀ : Cloud.Slice F S.C a q x l) (hq : q ≤ 1/4)
    (hf : PositiveSource f B) (hs : 4*l ≤ μ S.T*r) (hu : μ S.T*r ≤ u) :
    ∃ W, Paid (F.region 0 (δ*r)) (F.site (F.blank u 0 f))
        (F.A - mask F (μ S.T*r) (F.blank u 0 f)) W ∧
      RadiusBound r (emptyFee S*a) (-(3/4+1/4)) W := by
  let b := μ S.T/4*r
  have hb : 4*b = μ S.T*r := by unfold b; ring
  have hm : μ S.T/4 ∈ Ioc (0:ℝ) 1 := by
    constructor <;> linarith only [(μ_top S.T).1,(μ_top S.T).2]
  have hi : 0 < b := mul_pos hm.1 h.pos
  have hj : b ≤ μ S.T*r := by linarith only [hb,hi]
  have he : l ≤ b := by linarith only [hb,hs]
  have hc := h₀.chain S.T b ⟨he,hj.trans ((h.le.trans h.within).trans h.mem.2)⟩
    b ⟨le_rfl,by linarith only [hi]⟩
  have hr := hl.extend he (by linarith only [hj,h.thin])
  have hk := hr.paid_step le_rfl hj h.thin (hf.blank F u 0) hc.prepared.scalar.bounded
    hc.prepared.inner_scalar 0
  have hh : F.removed b 0 (F.blank u 0 f) = 0 := by
    funext y
    rcases le_total ‖y-F.position 0‖ u with hy|hy
    · simp [Frame.removed,Frame.blank,cut_one (h.lower.trans_le hu) hy]
    simp [Frame.removed,cut_zero hi (hb.le.trans (hu.trans hy))]
  have hy : F.mask b 0 (F.blank u 0 f) (shift 0 F.A) = F.A := by
    funext σ
    simp only [Frame.mask,hh,neg_zero,Frame.weight,Source.Insertion.field_zero,
      Pi.zero_apply,Pi.mul_apply,exp_zero,mul_one,shift_zero]
  rw [hy] at hk
  refine ⟨_,hk.extend (F.region_mono 0 h.le),?_⟩
  have hv := (hc.scalar_bound h.mem hm hq).left S.P.wall.pos.le
  have hd := (RadiusBound.scale h.pos (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    (μ_mem S.T).1.le) (9/4:ℝ)).right S.P.field.positive.le
  rw [mul_assoc 8] at hd
  exact (hv.mul hd h.pos).change (by unfold emptyFee; ring) (by norm_num)

end Cube

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
