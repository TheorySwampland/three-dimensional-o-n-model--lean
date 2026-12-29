module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Action.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Scale
import Mathlib.Tactic.Ring

/-! # Isometric dilation with the positive spectrum normalization -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

variable {a : ℝ}

private theorem preserving (q : ℝ) (ha : 0 < a) :
    MeasurePreserving (fun x => a*x) (weight q)
      (ENNReal.ofReal (a^(-q)) • weight q) :=
  ⟨measurable_const.mul measurable_id,scale q ha⟩

private noncomputable def stretch (q : ℝ) (ha : 0 < a) : Lp ℂ 2 (weight q) →L[ℂ] Lp ℂ 2 (weight q) :=
  (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ _ (preserving q ha)).toContinuousLinearMap.comp
    (transfer q (le_refl (ENNReal.ofReal (a^(-q)) • weight q)))

private theorem stretch_apply (q : ℝ) (ha : 0 < a) (F : Lp ℂ 2 (weight q)) :
    ⇑(stretch q ha F) =ᵐ[weight q] fun x => F (a*x) := by
  exact (Lp.coeFn_compMeasurePreserving _ (preserving q ha)).trans
    ((preserving q ha).quasiMeasurePreserving.ae_eq_comp
      (transfer_apply q (le_refl (ENNReal.ofReal (a^(-q)) • weight q)) F))

private theorem norm_stretch (q : ℝ) (ha : 0 < a) (F : Lp ℂ 2 (weight q)) :
    ‖stretch q ha F‖ = (a^(-(q/2))) * ‖F‖ := by
  have he := transfer_apply q (le_refl (ENNReal.ofReal (a^(-q)) • weight q)) F
  change ‖Lp.compMeasurePreserving _ (preserving q ha)
    (transfer q (le_refl (ENNReal.ofReal (a^(-q)) • weight q)) F)‖ = _
  rw [Lp.norm_compMeasurePreserving,Lp.norm_def,eLpNorm_congr_ae he,scaled_norm,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ha.le _),← Real.rpow_mul ha.le,
    show -q*(1/2) = -(q/2) by ring]

noncomputable def dilation (q a : ℝ) (ha : 0 < a) :
    Lp ℂ 2 (weight q) →ₗᵢ[ℂ] Lp ℂ 2 (weight q) where
  toLinearMap := (a^(q/2) : ℝ) • (stretch q ha).toLinearMap
  norm_map' F := by
    change ‖(a^(q/2) : ℝ) • stretch q ha F‖ = _
    rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ha.le _),norm_stretch,← mul_assoc,
      ← Real.rpow_add ha,add_neg_cancel,Real.rpow_zero,one_mul]

theorem dilation_apply (q a : ℝ) (ha : 0 < a) (F : Lp ℂ 2 (weight q)) :
    ⇑(dilation q a ha F) =ᵐ[weight q] fun x => (a^(q/2) : ℝ) • F (a*x) :=
  (Lp.coeFn_smul _ (stretch q ha F)).trans
    ((stretch_apply q ha F).fun_comp fun z => (a^(q/2) : ℝ) • z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
