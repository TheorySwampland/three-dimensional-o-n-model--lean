module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Transfer
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Use the same large source hole to compare two representatives
on each side of a later two-point estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Price (Paid Hole)

variable {F : Frame} {B u v w : ℝ} {P : Pricing F.ν B} {f : Point 2 → ℝ}
    {q : Hole} {X : Observable}

theorem Fits.paid_two (h : F.Fits q u) (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w)
    (hr : F.Ready P w) (hf : PositiveSource f B) :
    Paid (F.region q.x w) (F.site f)
      (F.mask u q.x f q.value - F.mask v q.x f q.value -
        F.mask w q.x f (q.value * F.field (F.band u v q.x f)))
      (2 * P.A * q.charge * (expense (8*w)^2 * P.C)) := by
  have h₁ := h.paid_linear hu (huv.trans hvw) hr hf
  have h₂ := (h.mono huv).paid_linear (hu.trans_le huv) hvw hr hf
  have he : F.band u v q.x f = F.band u w q.x f - F.band v w q.x f := by
    rw [band,band,band,sub_sub_sub_cancel_right]
  have ha := (hf.band F q.x hu (huv.trans hvw)).integrable
  have hb := (hf.band F q.x (hu.trans_le huv) hvw).integrable
  rw [he,field_sub hr.smooth ha hb,mul_sub,mask_sub]
  convert h₁.sub h₂ using 1
  · abel
  · ring

theorem Ready.paid_linear (h : F.Ready P u) (huv : u ≤ v) (hvw : v ≤ w)
    (hw : 8*w ≤ 1) (hx : IsBoundedObservable X)
    (hs : DependsOn X (box (Count.inner (exp F.t) u) : Set Site))
    (hf : PositiveSource f B) (z : Site) :
    Paid (F.region z w) (F.site f)
      (F.mask u z f (shift z X) - F.mask v z f (shift z X) -
        F.mask w z f (shift z X * F.field (F.band u v z f)))
      (2 * P.A * prediction X (Count.inner (exp F.t) u) * (expense (8*w)^2 * P.C)) := by
  have hl := h.segment le_rfl (huv.trans hvw) hw
  obtain ⟨_,hq⟩ := hl.fits le_rfl z hx hs
  exact hq.paid_two h.positive huv hvw (h.extend (huv.trans hvw) hw) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
