module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Weight
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Restriction to a dominated spectral measure -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

variable {σ : Measure ℝ} {C : ℝ}

private noncomputable def copy (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q) :
    Lp ℂ 2 (weight q) →ₗ[ℂ] Lp ℂ 2 σ where
  toFun F := ((Lp.memLp F).of_measure_le_smul ENNReal.ofReal_ne_top h).toLp F
  map_add' F G := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ((Filter.EventuallyEq.trans ?_
      (Lp.coeFn_add _ _).symm)))
    exact ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_add F G)).trans
      ((MemLp.coeFn_toLp _).symm.add (MemLp.coeFn_toLp _).symm)
  map_smul' z F := by
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ((Filter.EventuallyEq.trans ?_
      (Lp.coeFn_smul z _).symm)))
    exact ((Measure.absolutelyContinuous_of_le_smul h).ae_eq (Lp.coeFn_smul z F)).trans
      (((Lp.memLp F).of_measure_le_smul ENNReal.ofReal_ne_top h).coeFn_toLp.symm.fun_comp
        (fun x => z • x))

private theorem copy_apply (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q) (F : Lp ℂ 2 (weight q)) :
    ⇑(copy q h F) =ᵐ[σ] ⇑F :=
  ((Lp.memLp F).of_measure_le_smul ENNReal.ofReal_ne_top h).coeFn_toLp

theorem scaled_norm (q C : ℝ) (F : Lp ℂ 2 (weight q)) :
    (eLpNorm F 2 (ENNReal.ofReal C • weight q)).toReal =
      (ENNReal.ofReal C).toReal ^ (1/2:ℝ) * ‖F‖ := by
  rw [eLpNorm_smul_measure_of_ne_zero_of_ne_top (by norm_num) (by norm_num),smul_eq_mul,
    ENNReal.toReal_mul,← ENNReal.toReal_rpow,Lp.norm_def]
  simp

noncomputable def transfer (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q) :
    Lp ℂ 2 (weight q) →L[ℂ] Lp ℂ 2 σ :=
  (copy q h).mkContinuous ((ENNReal.ofReal C).toReal ^ (1/2:ℝ)) fun F => by
    rw [← scaled_norm,Lp.norm_def,eLpNorm_congr_ae
      (copy_apply q h F)]
    exact ENNReal.toReal_mono ((Lp.memLp F).smul_measure ENNReal.ofReal_ne_top).eLpNorm_ne_top
      (eLpNorm_mono_measure _ h)

theorem transfer_apply (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q) (F : Lp ℂ 2 (weight q)) :
    ⇑(transfer q h F) =ᵐ[σ] ⇑F :=
  copy_apply q h F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
