module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker.Normalization
public import Mathlib.MeasureTheory.Function.L2Space

/-! L² identities for the true sphere readings, before conditioning on
the ring reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

open MeasureTheory Marker

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} {a b c : ℝ}

theorem inner_eq (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hu hv
  rw [hu, hv, Real.inner_apply]

theorem square_eq (hf : MemLp f 2 μ) : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  simp only [sq]

theorem norm_le (h : Second μ f a) (ha : 0 ≤ a) : ‖h.1.toLp f‖ ≤ a := by
  have he := h.2
  rw [← square_eq h.1] at he
  exact le_of_sq_le_sq he ha

theorem second_of_norm (hf : MemLp f 2 μ) (h : ‖hf.toLp f‖ ≤ a) : Second μ f a :=
  ⟨hf, (square_eq hf).symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) h 2)⟩

theorem enlarge (h : Second μ f a) (ha : 0 ≤ a) (he : a ≤ b) : Second μ f b :=
  second_of_norm h.1 ((norm_le h ha).trans he)

theorem add (hf : Second μ f a) (hg : Second μ g b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Second μ (f+g) (a+b) := by
  apply second_of_norm (hf.1.add hg.1)
  rw [MemLp.toLp_add hf.1 hg.1]
  exact (norm_add_le _ _).trans (add_le_add (norm_le hf ha) (norm_le hg hb))

theorem multiply (c : ℝ) (hf : Second μ f a) (ha : 0 ≤ a) :
    Second μ (c • f) (|c| * a) := by
  apply second_of_norm (hf.1.const_smul c)
  rw [MemLp.toLp_const_smul c hf.1, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le hf ha) (abs_nonneg _)

theorem pairing (hf : Second μ f a) (hg : Second μ g b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |∫ x, f x * g x ∂μ| ≤ a*b := by
  rw [← inner_eq hf.1 hg.1]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (norm_le hf ha) (norm_le hg hb) (norm_nonneg _) ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
