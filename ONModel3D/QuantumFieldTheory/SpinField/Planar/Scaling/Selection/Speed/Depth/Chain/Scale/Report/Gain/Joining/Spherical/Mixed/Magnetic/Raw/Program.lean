module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Program
import Mathlib.Tactic.Positivity

/-! Extract the priced raw program from its printed estimate. The construction works on the wider fitted frame as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network Mixed.Terminal Pocket Acceleration.Start
open Real (exp)
open Speed.Depth.Radial.Magnetic.Word
variable {κ : Type} [Fintype κ] {F : Frame κ} {b : Book κ}
    {o : F.Tables} {t : Grade.Gain F o} {η : Wide} {A C Δ K M U C' a : ℝ}
    {w : Atlas.Space}

local notation "χ" => AddMonoidHom.id ℝ
local notation "B" => F.ratio.val
local notation "S" => Grade.Raw t b η C A Δ

theorem estimate (p : S) :
    Mixed.Terminal.Estimate b p.L p.D F χ (base t η) (mark t η) (height C η) (slope F η) (fun _ => True) := by
  intro v hv ht _
  have hu := zero_lt_one.trans_le t.one
  change ‖p.L (b.state p.L p.D F v)‖ ≤ _
  rw [Real.norm_eq_abs,← b.state_eq p.L p.D p.printed hv ht]
  have hC := (zero_le_one.trans (le_max_left _ _)).trans p.paid
  refine le_trans ?_ (scalar_le (v := v) hC t η)
  rw [le_div_iff₀ (pow_pos hu _),mul_comm]
  exact (t.value_bound η p.x v).trans (mul_le_mul_of_nonneg_right p.paid
    (load_pos F.ratio.property F.cost_pos _ _).le)

theorem charge_le (p : S) {r : ℝ} (hr : 1 ≤ r) (hr' : r ≤ 16) (x : Leg) :
    ‖magnify p.δ (snap F r) x‖ ≤ bound F Δ := by
  let a := x.2.1.val/(snap F r x).val
  have hp := (snap F r x).property
  obtain ⟨h₁,h₂⟩ := snap_range F (zero_lt_one.trans_le hr) x
  have ha : 1 ≤ a := hr.trans ((le_div_iff₀ hp).mpr h₁)
  have hb : a ≤ 16*F.period :=
    ((div_le_iff₀ hp).mpr h₂).trans (mul_le_mul_of_nonneg_right hr' F.period_pos.le)
  change ‖a^p.δ‖ ≤ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans ha) _)]
  exact (Real.rpow_le_rpow_of_exponent_le ha (p.close.2.trans (le_max_right _ _))).trans
    (Real.rpow_le_rpow (zero_le_one.trans ha) hb (le_max_left _ _))

theorem estimate_strong (p : Grade.Raw t b η C A Δ)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
