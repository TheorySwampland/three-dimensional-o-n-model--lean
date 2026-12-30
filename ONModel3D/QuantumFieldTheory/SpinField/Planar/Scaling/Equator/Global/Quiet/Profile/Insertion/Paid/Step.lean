module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Paid.Cost

/-! One enlargement of the hole, retaining the representative
needed for a second signed insertion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Stress.Fixed
open QFTInfra.Foundation (Point)
open Price (Paid Hole)

variable {F : Frame} {B u v : ℝ} {P : Pricing F.ν B} {f : Point 2 → ℝ} {q : Hole}

theorem Fits.paid_step (h : F.Fits q u) (hu : 0 < u) (huv : u ≤ v)
    (hr : F.Ready P v) (hf : PositiveSource f B) :
    Paid (F.region q.x v) (F.site f)
      (F.mask u q.x f q.value - F.mask v q.x f q.value) (P.A * q.charge * (expense (8*v) * P.C)) := by
  have hk := (hf.band F q.x hu huv).toCompactSource
  have hd := h.band_covers hu huv f
  have hb : IsBoundedObservable (F.weight (F.band u v q.x f)-1) :=
    (covered_weight hr.smooth hk).sub (.of_continuous continuous_const)
  rw [mask_difference hr.smooth hf]
  refine (h.mono huv).paid hr hf hb ?_ fun D hD => (h.paid_window hu huv hr hf hD).increment
  intro σ τ e
  exact congrArg (· - 1) (hd.weight_support hr.smooth hk.integrable e)

theorem Fits.paid_linear (h : F.Fits q u) (hu : 0 < u) (huv : u ≤ v)
    (hr : F.Ready P v) (hf : PositiveSource f B) :
    Paid (F.region q.x v) (F.site f)
      (F.mask u q.x f q.value - F.mask v q.x f q.value -
        F.mask v q.x f (q.value * F.field (F.band u v q.x f)))
      (P.A * q.charge * (expense (8*v)^2 * P.C)) := by
  have hk := (hf.band F q.x hu huv).toCompactSource
  have hd := h.band_covers hu huv f
  have hb : IsBoundedObservable (F.weight (F.band u v q.x f)-1-F.field (F.band u v q.x f)) :=
    ((covered_weight hr.smooth hk).sub (.of_continuous continuous_const)).sub (covered_field hr.smooth hk)
  rw [mask_difference hr.smooth hf,← mask_sub,← mul_sub]
  refine (h.mono huv).paid hr hf hb ?_ fun D hD => (h.paid_window hu huv hr hf hD).error
  intro σ τ e
  exact congrArg₂ (· - ·) (congrArg (· - 1) (hd.weight_support hr.smooth hk.integrable e))
    (hd.field_support hr.smooth hk e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
