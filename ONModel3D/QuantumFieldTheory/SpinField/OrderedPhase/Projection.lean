module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Definition
import ONModel3D.Definition.Ising

/-! Orthogonal projection in spin space, its action on Schwartz tests and
the absence of longitudinal fluctuations in a transverse Gaussian law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace

variable {N : ℕ+} {e : Spin N} {α : ℝ} {μ : FieldLaw N}

/-- The orthogonal projection onto the tangent hyperplane at `e`. -/
def transverse (e : Spin N) : SpinSpace N →L[ℝ] SpinSpace N :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ e.val).smulRight e.val

theorem transverse_apply (e : Spin N) (v : SpinSpace N) :
    transverse e v = v - ⟪e.val, v⟫_ℝ • e.val := rfl

theorem inner_transverse (e : Spin N) (v : SpinSpace N) :
    ⟪e.val, transverse e v⟫_ℝ = 0 := by
  rw [transverse_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp

theorem transverse_idem (e : Spin N) (v : SpinSpace N) :
    transverse e (transverse e v) = transverse e v := by
  rw [transverse_apply e (transverse e v), inner_transverse, zero_smul, sub_zero]

theorem transverse_axis (e : Spin N) (c : ℝ) : transverse e (c • e.val) = 0 := by
  rw [transverse_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
  simp

theorem transverse_inner (e : Spin N) (v w : SpinSpace N) :
    ⟪transverse e v, transverse e w⟫_ℝ =
      ⟪v,w⟫_ℝ - ⟪v,e.val⟫_ℝ * ⟪e.val,w⟫_ℝ := by
  rw [transverse_apply e v, inner_sub_left, real_inner_smul_left, inner_transverse, mul_zero,
    sub_zero, transverse_apply, inner_sub_right, real_inner_smul_right, mul_comm]

theorem norm_transverse_le (e : Spin N) (v : SpinSpace N) : ‖transverse e v‖ ≤ ‖v‖ := by
  have he := transverse_inner e v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm e.val] at he
  exact le_of_sq_le_sq (he.trans_le (sub_le_self _ (mul_self_nonneg _))) (norm_nonneg _)

/-- Project all test values using a single continuous linear map on Schwartz space. -/
def transverseTest (e : Spin N) : SpinTest N →L[ℝ] SpinTest N :=
  SchwartzMap.postcompCLM (transverse e)

theorem transverseTest_apply (e : Spin N) (f : SpinTest N) (x : Point 2) :
    transverseTest e f x = transverse e (f x) := rfl

theorem transverseKernel_eq (e : Spin N) (f g : SpinTest N) (p : Point 2 × Point 2) :
    transverseKernel e f g p =
      ⟪transverseTest e f p.1, transverseTest e g p.2⟫_ℝ /
        (4 * Real.pi * Real.sqrt (∑ i, (p.1 i - p.2 i) ^ 2)) := by
  rw [transverseTest_apply, transverseTest_apply, transverse_inner, transverseKernel]

theorem transverseKernel_zero_of_longitudinal (e : Spin N) {f : SpinTest N}
    (hf : ∀ x, ∃ c : ℝ, f x = c • e.val) (g : SpinTest N) :
    transverseKernel e f g = 0 := by
  funext p
  obtain ⟨c,hc⟩ := hf p.1
  rw [transverseKernel_eq, transverseTest_apply, hc, transverse_axis, inner_zero_left, zero_div]
  rfl

theorem transverse_one (e : Spin 1) (v : SpinSpace 1) : transverse e v = 0 := by
  have h := inner_transverse e v
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
  change (∑ i : Fin 1, transverse e v i * star (e.val i)) = 0 at h
  rw [Fin.sum_univ_one, star_trivial] at h
  ext i
  have hi := Subsingleton.elim (α := Fin 1) i 0
  rw [hi]
  have hn : e.val 0 ≠ 0 := by
    rcases Ising.coordinate e with he | he <;> rw [he] <;> norm_num
  exact (mul_eq_zero.mp h).resolve_right hn

theorem transverseKernel_one (e : Spin 1) (f g : SpinTest 1) :
    transverseKernel e f g = 0 := by
  funext p
  rw [transverseKernel_eq, transverseTest_apply, transverse_one, inner_zero_left, zero_div]
  rfl

theorem integrable_sq_eval_of_gaussian (μ : FieldLaw N) (f : SpinTest N)
    (hg : IsGaussian (μ.toMeasure.map (fun ω => ω f))) :
    Integrable (fun ω => (ω f)^2) μ.toMeasure := by
  have he : Continuous fun ω : Field N => ω f := continuous_eval_const f
  have h : MemLp (fun ω => ω f) 2 μ.toMeasure :=
    (memLp_map_measure_iff (g := id) continuous_id.aestronglyMeasurable
      he.measurable.aemeasurable).mp
      (IsGaussian.memLp_dual _ (ContinuousLinearMap.id ℝ ℝ) 2 (by simp))
  exact h.integrable_sq

theorem eval_ae_zero_of_kernel_zero (h : IsTransverseFreeField e α μ)
    (f : SpinTest N) (hz : transverseKernel e f f = 0) :
    ∀ᵐ ω ∂μ.toMeasure, ω f = 0 := by
  have hs : (∫ ω, (ω f)^2 ∂μ.toMeasure) = 0 := by
    simpa [pow_two, hz] using (h.2 f f).2
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    (integrable_sq_eval_of_gaussian μ f (h.1 f).1)).mp hs
  filter_upwards [ha] with ω hω
  exact sq_eq_zero_iff.mp hω

/-- A purely longitudinal test has zero reading almost surely. -/
theorem longitudinal_ae_zero (h : IsTransverseFreeField e α μ) {f : SpinTest N}
    (hf : ∀ x, ∃ c : ℝ, f x = c • e.val) :
    ∀ᵐ ω ∂μ.toMeasure, ω f = 0 :=
  eval_ae_zero_of_kernel_zero h f (transverseKernel_zero_of_longitudinal e hf f)

theorem eval_transverseTest_ae (h : IsTransverseFreeField e α μ) (f : SpinTest N) :
    ∀ᵐ ω ∂μ.toMeasure, ω (transverseTest e f) = ω f := by
  have hl : ∀ x, ∃ c : ℝ, (f - transverseTest e f) x = c • e.val := by
    intro x
    exact ⟨⟪e.val, f x⟫_ℝ, sub_sub_cancel _ _⟩
  filter_upwards [longitudinal_ae_zero h hl] with ω hω
  rw [map_sub] at hω
  exact (sub_eq_zero.mp hω).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
