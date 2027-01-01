module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Protection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Uniform
import Mathlib.Tactic.Positivity

/-! Apply the measured gain on the larger legal domain at the original
price. Within the smaller domain we can increase both coefficients
to pay for a second chart change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Network Network.Flow Network.Flow.Mark
open Mixed.Terminal
open Speed.Depth.Radial.Magnetic.Word
open Acceleration.Start
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {U : ℝ} {o : F.Tables} {t : Grade.Gain F o} {η : Wide} {A C Δ C' a : ℝ}
local notation "χ" => AddMonoidHom.id ℝ

theorem estimate_strong (p : Grade.Sample t b η C A Δ)
    (hf : Fit F) (hu : F.protect ≤ U) (hc : base t η ≤ C') (ha : mark t η ≤ a) :
    Mixed.Terminal.Estimate b p.L p.D {F with protect := U} χ C' a (height C η) (slope F η)
      (fun _ => True) := by
  intro v hv ht _
  change Legal U F.ratio.val v.2 at hv
  have he := estimate p v (Stitch.relax hf.one hu F.ratio_ge hv) ht (fun _ => trivial)
  rw [Stitch.state (G := {F with protect := U}) hu rfl hf b p.L p.D hv]
  have hq : 0 ≤ C := (zero_le_one.trans (le_max_left _ _)).trans p.paid
  refine he.trans (mul_le_mul_of_nonneg_right ?_
    (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (Real.exp_pos _).le))
  have h₁ := zero_le_one.trans (rate t η).large
  have h₂ := (mark_pos t η).le
  exact mul_le_mul (pow_le_pow_left₀ h₁ hc _) (pow_le_pow_left₀ h₂ ha _)
    (pow_nonneg h₂ _) (pow_nonneg (h₁.trans hc) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
