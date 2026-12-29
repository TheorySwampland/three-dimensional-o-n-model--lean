module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! Two predictions close to the same local mean give a small
residual pairing with every square-integrable remote test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory
open OrderedPhase.Wick (abs_integral_mul_le_sqrt)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F G : Ω → ℝ} {u v s : MeasurableSpace Ω} {a b : ℝ}

omit [IsProbabilityMeasure μ] in
theorem compare (hF : MemLp F 2 μ) (hG : MemLp G 2 μ) (ha : 0 ≤ a)
    (hu : (∫ x, |(μ[F | u]) x - (μ[F | s]) x|^2 ∂μ) ≤ a^2) :
    |(∫ x, (μ[F | u]) x * G x ∂μ) - ∫ x, (μ[F | s]) x * G x ∂μ| ≤
      a * Real.sqrt (∫ x, G x ^ 2 ∂μ) := by
  let : MeasurableSpace Ω := mΩ
  have hm (t : MeasurableSpace Ω) : MemLp (μ[F | t]) 2 μ :=
    hF.condExp (by norm_num)
  have he := integral_sub ((hm u).integrable_mul hG) ((hm s).integrable_mul hG)
  simp only [Pi.mul_apply] at he
  rw [← he]
  simp_rw [← sub_mul]
  refine (abs_integral_mul_le_sqrt ((hm u).sub (hm s)).integrable_sq hG.integrable_sq).trans ?_
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨ha,?_⟩) (Real.sqrt_nonneg _)
  simpa only [sq_abs,Pi.sub_apply] using hu

theorem residual (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hle : u ≤ mΩ) (hg : Measurable[u] G) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : (∫ x, |(μ[F | u]) x - (μ[F | s]) x|^2 ∂μ) ≤ a^2)
    (hv : (∫ x, |(μ[F | v]) x - (μ[F | s]) x|^2 ∂μ) ≤ b^2) :
    |(∫ x, F x * G x ∂μ) - ∫ x, (μ[F | v]) x * G x ∂μ| ≤
      (a+b) * Real.sqrt (∫ x, G x ^ 2 ∂μ) := by
  let : MeasurableSpace Ω := mΩ
  have he := condExp_mul_of_stronglyMeasurable_right hg.stronglyMeasurable
    (hF.integrable_mul hG) (hF.integrable (by norm_num))
  have hi := (integral_condExp (μ := μ) (f := F * G) hle).symm.trans (integral_congr_ae he)
  simp only [Pi.mul_apply] at hi
  rw [hi,add_mul]
  refine (abs_sub_le _ (∫ x, (μ[F | s]) x * G x ∂μ) _).trans
    (add_le_add (compare hF hG ha hu) ?_)
  rw [abs_sub_comm]
  exact compare hF hG hb hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
