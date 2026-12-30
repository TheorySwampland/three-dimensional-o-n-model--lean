module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Transfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Expand two punctured readings at the same larger source hole.
The two linear terms leave exactly the magnetic field of the band
between the original holes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Price (Hole)

variable {F : Frame} {B C M u v w : ℝ} {P : Pricing F.ν B} {q : Hole}
    {H X : Observable} {f : Point 2 → ℝ} {z : Site}

theorem band_difference (hρ : 0 < F.ρ) (hf : PositiveSource f B)
    (hx : IsBoundedObservable X) (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w) (z : Site) :
    F.read f (F.blank w z f) (X * F.field (F.band u w z f)) -
      F.read f (F.blank w z f) (X * F.field (F.band v w z f)) =
      F.read f (F.blank w z f) (X * F.field (F.band u v z f)) := by
  have h₁ := hf.band F z hu (huv.trans hvw)
  have h₂ := hf.band F z (hu.trans_le huv) hvw
  have he : F.band u v z f = F.band u w z f - F.band v w z f := by
    rw [band,band,band,sub_sub_sub_cancel_right]
  rw [he,field_sub hρ h₁.integrable h₂.integrable,mul_sub]
  exact (read_sub hρ (hf.blank F w z).toCompactSource
    (hx.mul (covered_field hρ h₁.toCompactSource))
    (hx.mul (covered_field hρ h₂.toCompactSource))).symm

theorem Fits.two_steps (h : F.Fits q u) (P : Pricing F.ν B)
    (hρ : 0 < F.ρ) (hu : 0 < u) (huv : u ≤ v) (hvw : v ≤ w)
    (hw : 8*w ≤ 1) (hl : 1 ≤ 8*w*exp F.t) (hN : P.n ≤ ⌈8*w*exp F.t⌉₊)
    (hf : PositiveSource f B) (ho : Outside q H M) :
    |F.read f (F.blank u q.x f) (q.value * H) - F.read f (F.blank v q.x f) (q.value * H) -
      F.read f (F.blank w q.x f) (q.value * H * F.field (F.band u v q.x f))| ≤
        2 * P.A * q.charge * (M * (expense (8*w)^2 * P.C)) := by
  have h₁ := h.linear_step P.free hρ hu (huv.trans hvw) hw hl P.field hN hf P.wall ho
  have h₂ := (h.mono huv).linear_step P.free hρ (hu.trans_le huv) hvw hw hl P.field hN hf P.wall ho
  rw [← band_difference (X := q.value * H) hρ hf (q.value_bounded.mul ho.bounded)
    hu huv hvw q.x]
  obtain ⟨hh,hh'⟩ := abs_le.mp h₁
  obtain ⟨hk,hk'⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith only [hh,hk'],by linarith only [hh',hk]⟩

theorem Ready.linear (h : F.Ready P u) (huv : u ≤ v) (hvw : v ≤ w) (hw : 8*w ≤ 1)
    (hx : IsBoundedObservable X) (hs : DependsOn X (box (Count.inner (exp F.t) u) : Set Site))
    (hf : PositiveSource f B) (ho : F.Clear w z H M) :
    |F.through z f X H u - F.through z f X H v -
      F.read f (F.blank w z f) (shift z X * H * F.field (F.band u v z f))| ≤
        2 * P.A * prediction X (Count.inner (exp F.t) u) * (M * (expense (8*w)^2 * P.C)) := by
  have huw := huv.trans hvw
  have hg := h.segment le_rfl huw hw
  obtain ⟨hl,hq⟩ := hg.fits le_rfl z hx hs
  have h₁ := mul_le_mul_of_nonneg_right huw (exp_pos F.t).le
  have h₂ : 1 ≤ 8*w*exp F.t := by linarith only [h₁,hg.large]
  have hn : P.n ≤ ⌈8*w*exp F.t⌉₊ :=
    hg.local_size.trans (Nat.ceil_mono (by linarith only [h₁]))
  exact hq.two_steps P h.smooth h.positive huv hvw hw h₂ hn hf
    (ho.outside huw hl hx hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
