module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Local.Charge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place both linearized increments on the same outer guard.
The field in either band is measured at its own small dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_zero expense)
open Equator.Quiet.Profile.Insertion.Frame (transferCost)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {F : Frame} {B d r u v w b M C a q l σ K H E x : ℝ} {z : Site}
    {f g ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν} {Y : Hole}

namespace Dose

theorem double (h : Dose F Y.x f g B r d) (hy : F.Fits Y u)
    (hu : 0 < u) (hv : u ≤ v) (hw : v ≤ w) (hr : 4*w ≤ r) (hp : F.Ready P w) :
    Paid (F.region Y.x w) (F.site f)
      (F.mask u Y.x f Y.value - F.mask v Y.x f Y.value -
        F.mask w Y.x f (Y.value * F.field (F.band u v Y.x f)))
      (d*(2*P.A * Y.charge * (expense (8*w)^2 * P.C))) := by
  have h₁ := h.linear hy hu (hv.trans hw) hr hp
  have h₂ := h.linear (hy.mono hv) (hu.trans_le hv) hw hr hp
  have he : F.band u v Y.x f = F.band u w Y.x f - F.band v w Y.x f := by
    rw [Frame.band,Frame.band,Frame.band,sub_sub_sub_cancel_right]
  have ha := (h.source.band F Y.x hu (hv.trans hw)).integrable
  have hb := (h.source.band F Y.x (hu.trans_le hv) hw).integrable
  rw [he,Frame.field_sub hp.smooth ha hb,mul_sub,Frame.mask_sub]
  convert h₁.sub h₂ using 1
  · abel
  · ring

theorem adjacent (h : Dose F z f g B r d) (p : F.Transition T u v C a q x)
    (hp : F.Ready P u) (hm : 8*(T.margin*u) ≤ 1) (hr : 4*(T.margin*u) ≤ r) :
    Paid (F.region z (T.margin*u)) (F.site f)
      (F.mask u z f (shift z F.A) - F.mask v z f (shift z F.A) -
        F.mask (T.margin*u) z f (shift z F.A * F.field (F.band u v z f)))
      (d*(2*P.A * prediction F.A (Count.inner (exp F.t) u) *
        (expense (8*(T.margin*u))^2 * P.C))) := by
  have hv := p.adjacent.2.trans (T.margin_mul hp.positive.le)
  have hh := p.adjacent.1.trans hv
  obtain ⟨_,hy⟩ := (hp.segment le_rfl hh hm).fits le_rfl z p.prepared.scalar.bounded
    p.prepared.inner_scalar
  exact double h hy hp.positive p.adjacent.1 hv hr (hp.extend hh hm)

end Dose

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
