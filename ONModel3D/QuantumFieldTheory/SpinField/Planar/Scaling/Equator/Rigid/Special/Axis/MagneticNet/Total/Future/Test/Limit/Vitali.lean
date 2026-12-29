module

public import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic.NormNum

/-! A uniform eighth norm upgrades convergence in measure to convergence in the fourth norm. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Filter MeasureTheory
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}

theorem fourth_limit_of_eighth_bound {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hm : ∀ n, AEStronglyMeasurable (f n) μ) (hb : ∀ n, eLpNorm (f n) 8 μ ≤ C)
    (ht : TendstoInMeasure μ f atTop g) :
    MemLp g 8 μ ∧ Tendsto (fun n => eLpNorm (f n - g) 4 μ) atTop (𝓝 0) := by
  have hb' := eLpNorm_le_of_tendstoInMeasure (.of_forall hb) ht hm
  have hmem : MemLp g 8 μ := memLp_iff.mpr (hb'.trans_lt (lt_top_iff_ne_top.mpr hC))
  refine ⟨hmem, tendsto_Lp_finite_of_tendstoInMeasure (by norm_num) (by norm_num) hm
    (hmem.mono_exponent (by norm_num)) ?_ ht⟩
  let D := max 1 C
  have hd₀ : D ≠ 0 := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
  have hdtop : D ≠ ⊤ :=
    (max_lt (by simp : (1 : ℝ≥0∞) < ⊤) (lt_top_iff_ne_top.mpr hC)).ne
  refine unifIntegrable_iff'.mpr fun ε hε => ⟨(ε / D)^8, ?_, ?_⟩
  · exact ENNReal.pow_pos (ENNReal.div_pos hε.ne' hdtop) _
  intro n s hs hs'
  have hnorm := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ.restrict s)
    (p := 4) (q := 8) (by norm_num) (hm n).restrict
  rw [Measure.restrict_apply_univ] at hnorm
  have hexp : 1 / (4 : ℝ≥0∞).toReal - 1 / (8 : ℝ≥0∞).toReal = (8 : ℝ)⁻¹ := by norm_num
  rw [hexp] at hnorm
  have hD : eLpNorm (f n) 8 (μ.restrict s) ≤ D :=
    ((eLpNorm_restrict_le (f n) 8 μ s).trans (hb n)).trans (le_max_right _ _)
  have hR : μ s ^ (8 : ℝ)⁻¹ ≤ ((ε / D)^8) ^ (8 : ℝ)⁻¹ :=
    ENNReal.rpow_le_rpow hs' (by norm_num)
  refine hnorm.trans ((mul_le_mul' hD hR).trans_eq ?_)
  rw [show (8 : ℝ)⁻¹ = ((↑(8:ℕ):ℝ)⁻¹) by norm_num,
    ENNReal.pow_rpow_inv_natCast (by decide), ENNReal.mul_div_cancel hd₀ hdtop]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
end
