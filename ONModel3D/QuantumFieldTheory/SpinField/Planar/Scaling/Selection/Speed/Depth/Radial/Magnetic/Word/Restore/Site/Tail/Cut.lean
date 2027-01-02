module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Radial.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Clip only the already fixed exterior product. Its lost mass is controlled
by an arbitrarily high fixed moment even with one additional moving probe. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open MeasureTheory Filter
open Meet.Marker (Second)
open Meet.Calibration (second_of_norm square_eq pairing enlarge)
open scoped Classical Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f g h q u : Ω → ℝ}
    {a b c C T : ℝ} {k : ℕ}

def keep (T : ℝ) (h : Ω → ℝ) := fun ω => if |h ω| ≤ T then h ω else 0

omit [MeasurableSpace Ω] in
theorem keep_measurable {m : MeasurableSpace Ω} (hh : Measurable[m] h) (T : ℝ) :
    Measurable[m] (keep T h) :=
  Measurable.ite (measurableSet_le hh.abs measurable_const) hh measurable_const

omit [MeasurableSpace Ω] in
theorem keep_le (hT : 0 ≤ T) (h : Ω → ℝ) (ω : Ω) : |keep T h ω| ≤ T := by
  unfold keep
  split
  · assumption
  rwa [abs_zero]

omit [MeasurableSpace Ω] in
theorem lost_le (hT : 0 < T) (k : ℕ) (h : Ω → ℝ) (ω : Ω) :
    |(h-keep T h) ω| ≤ (T^k)⁻¹ * |(h^(k+1)) ω| := by
  simp only [Pi.sub_apply,Pi.pow_apply,keep]
  split
  · rw [sub_self,abs_zero]
    positivity
  rename_i he
  rw [sub_zero,abs_pow,le_inv_mul_iff₀ (pow_pos hT k),pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le (le_of_not_ge he) k)
    (abs_nonneg _)

theorem cut_second (hh : Measurable h) (hT : 0 ≤ T)
    (hg : Second μ g b) (hb : 0 ≤ b) :
    Second μ (keep T h*g) (T*b) := by
  have he := Meet.Calibration.multiply T hg hb
  rw [abs_of_nonneg hT] at he
  have hv := hg.1.aestronglyMeasurable
  have hu : AEStronglyMeasurable (keep T h*g) μ :=
    (keep_measurable hh T).aestronglyMeasurable.mul hv
  have hm (ω) : |(keep T h*g) ω| ≤ |(T • g) ω| := by
    rw [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg hT]
    exact mul_le_mul_of_nonneg_right (keep_le hT h ω) (abs_nonneg _)
  have hp := he.1.mono hu (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hm ω)
  refine ⟨hp,(integral_mono hp.integrable_sq he.1.integrable_sq ?_).trans he.2⟩
  intro ω
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hm ω) 2

theorem lost_second (hh : Measurable h) (hT : 0 < T)
    (hf : Second μ (h^(k+1)) a) (ha : 0 ≤ a) :
    Second μ (h-keep T h) ((T^k)⁻¹*a) := by
  have he := Meet.Calibration.multiply ((T^k)⁻¹) hf ha
  rw [abs_of_pos (inv_pos.mpr (pow_pos hT _))] at he
  refine second_mono he (hh.sub (keep_measurable hh T)) fun ω => ?_
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos hT _))]
  exact lost_le hT _ _ _

theorem lost_extra (hh : Measurable h) (hT : 0 < T) (hg : Measurable g)
    (hf : Second μ (h^(k+1)*g) a) (ha : 0 ≤ a) :
    Second μ ((h-keep T h)*g) ((T^k)⁻¹*a) := by
  have he := Meet.Calibration.multiply ((T^k)⁻¹) hf ha
  rw [abs_of_pos (inv_pos.mpr (pow_pos hT _))] at he
  refine second_mono he ((hh.sub (keep_measurable hh T)).mul hg) fun ω => ?_
  rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr (pow_pos hT _)),
    Pi.mul_apply,Pi.mul_apply,abs_mul,abs_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lost_le hT _ _ _) (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
