module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Band.Oscillation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Opposite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Keep a magnetic band together with its contact subtraction.
The reading lives at the original center even when the physical
source was sampled about a translated site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_sub shift_smul)
open Selection.Observation.Estimate.Single (spin spin_local)

variable {F : Frame} {u v B : ℝ} {z : Site} {f : Point 2 → ℝ}

def packet (F : Frame) (u v : ℝ) (z : Site) (f : Point 2 → ℝ) : Observable :=
  (amp F.ν F.t)⁻¹ • (Count.opposite (Count.inner (exp F.t) u)
    (F.bandWeight u v z f) F.A 0 - (f (F.position z) * (F.count u - F.count v)) • spin 0)

theorem packet_bounded (h : IsBoundedObservable F.A) (u v : ℝ) (z : Site) (f : Point 2 → ℝ) :
    IsBoundedObservable (F.packet u v z f) :=
  ((Count.opposite_bounded h _ _ _).sub ((coordinate_bounded 0 0).smul _)).smul _

theorem packet_support (h : DependsOn F.A (box (Count.inner (exp F.t) u) : Set Site))
    (v : ℝ) (z : Site) (f : Point 2 → ℝ) :
    DependsOn (F.packet u v z f) (box (4096*Count.inner (exp F.t) u) : Set Site) := by
  intro σ τ he
  simp only [packet,Pi.smul_apply,Pi.sub_apply,
    Count.opposite_support h (F.bandWeight u v z f) 0 he,(spin_local _).support 0 he]

theorem packet_shift (hρ : 0 < F.ρ) (hu : 0 < u) (hv : v ∈ Icc u (2*u))
    (ht : 128 ≤ u*exp F.t) (hm : F.ρ + exp (-F.t) ≤ u/2)
    (hf : PositiveSource f B) (z : Site) :
    shift z (F.packet u v z f) = shift z F.A * F.field (F.band u v z f) -
      (f (F.position z) * (F.count u - F.count v)) • shift z F.bare := by
  rw [packet,band_opposite hρ hu hv ht hm hf,smul_sub,shift_sub,bare]
  simp only [shift_smul]
  rw [smul_comm (amp F.ν F.t)⁻¹ (f (F.position z) * _)]

theorem packet_split (F : Frame) (u v : ℝ) (z : Site) (f : Point 2 → ℝ) :
    F.packet u v z f = (amp F.ν F.t)⁻¹ •
      (f (F.position z) • (F.reversed u v 0 - (F.count u-F.count v) • spin 0) +
        Count.opposite (Count.inner (exp F.t) u) (F.bandError u v z f) F.A 0) := by
  rw [packet,reversed,bandError,Count.opposite_error,smul_sub (f (F.position z)),smul_smul]
  congr 1
  abel

theorem packet_le (hx : IsBoundedObservable F.A) (hf : PositiveSource f B) {n : ℕ} {P Q : ℝ}
    (hr : prediction (F.reversed u v 0 - (F.count u-F.count v) • spin 0) n / amp F.ν F.t ≤ P)
    (he : prediction (Count.opposite (Count.inner (exp F.t) u) (F.bandError u v z f) F.A 0) n /
      amp F.ν F.t ≤ Q) : prediction (F.packet u v z f) n ≤ B * P + Q := by
  let X := F.reversed u v 0 - (F.count u-F.count v) • spin 0
  let Y := Count.opposite (Count.inner (exp F.t) u) (F.bandError u v z f) F.A 0
  have hX : IsBoundedObservable X :=
    (Count.opposite_bounded hx _ _ _).sub ((coordinate_bounded 0 0).smul _)
  have hY : IsBoundedObservable Y := Count.opposite_bounded hx _ _ _
  have ha := amp_pos F.ν F.t
  rw [packet_split,prediction_smul,abs_of_pos (inv_pos.mpr ha),← div_eq_inv_mul]
  refine (div_le_div_of_nonneg_right (prediction_add_le (hX.smul _) hY n) ha.le).trans ?_
  rw [add_div,prediction_smul,abs_of_nonneg (hf.range _).1,mul_div_assoc]
  exact add_le_add (mul_le_mul (hf.range _).2 hr
    (div_nonneg (prediction_nonneg ..) ha.le) ((hf.range 0).1.trans (hf.range 0).2)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
