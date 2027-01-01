module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Denominator

/-! The common formal inverse is the tilt of the negative logarithm at unit constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade

open Finset PowerSeries WordJet
open UniqueCFT.Report (Law)
open Meet.Taylor (partition response series partition_unit series_coeff)
open scoped Classical

variable {n i j : ℕ} {x y : Pair}
    {Ω : Type} [Fintype Ω] (p : Law Ω)

set_option maxHeartbeats 700000


theorem negative_log {f : Direction} (hf : constantCoeff f = 1) :
    Shield.tilt (-logOf f) = f⁻¹ := by
  have h : constantCoeff f ≠ 0 := hf ▸ one_ne_zero
  have hu : f ≠ 0 := fun he => h (by rw [he,map_zero])
  apply mul_left_cancel₀ hu
  rw [PowerSeries.mul_inv_cancel _ h]
  have ht := Shield.tilt_add (constantCoeff_logOf hf)
    (show constantCoeff (-logOf f) = 0 by rw [map_neg,constantCoeff_logOf hf,neg_zero])
  rw [add_neg_cancel,Shield.tilt_zero,tilt_log hf] at ht
  exact ht.symm

theorem linked.inv (h : linked n x) (hz : constantCoeff x.1 = 1)
    (hr : ∀ t, constantCoeff (x.2 t) = 1) :
    linked n ((x.1)⁻¹,fun t => (x.2 t)⁻¹) := by
  have hx := (h.log hz hr).smul (-1)
  rw [neg_one_smul] at hx
  have he := hx.tilt
    (by simp only [Prod.fst_neg,map_neg,constantCoeff_logOf hz,neg_zero])
    (fun t => by simp only [Prod.snd_neg,Pi.neg_apply,map_neg,constantCoeff_logOf (hr t),neg_zero])
  simpa only [Prod.fst_neg,Prod.snd_neg,Pi.neg_apply,negative_log hz,negative_log (hr _)] using he


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Grade
end
