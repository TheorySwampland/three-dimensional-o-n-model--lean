module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Pulse.Scalar
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! The dyadic scalar costs characterize the first absolute moment of a finite measure. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Pulse

open MeasureTheory Finset
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}

private theorem continuous_cost (n : ℕ) : Continuous (cost n) := by
  unfold cost
  fun_prop

/-- Each individual dyadic cost is bounded and integrable. -/
theorem integrable_cost (hf : Measurable f) (n : ℕ) :
    Integrable (fun s => cost n (f s)) μ := by
  refine (integrable_const (4 * (2:ℝ)^n)).mono'
    (((continuous_cost n).measurable.comp hf).aestronglyMeasurable) (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (cost_nonneg n (f s)),cost,mul_comm 4]
  exact mul_le_mul_of_nonneg_left (by linarith only [Real.neg_one_le_cos (step n * f s)])
    (by positivity)

/-- An integrable first absolute moment is equivalent to a uniform bound on the
integrated dyadic costs of all finite prefixes. -/
theorem integrable_iff (hf : Measurable f) :
    Integrable f μ ↔ ∃ C : ℝ, ∀ N : ℕ, ∑ n ∈ range N, (∫ s, cost n (f s) ∂μ) ≤ C := by
  let S (N : ℕ) (x : X) := ∑ n ∈ range N, cost n (f x)
  have hSi (N : ℕ) : Integrable (S N) μ :=
    integrable_finsetSum _ fun n _ => integrable_cost hf n
  have hS (N : ℕ) : (∫ x, S N x ∂μ) = ∑ n ∈ range N, (∫ x, cost n (f x) ∂μ) :=
    integral_finsetSum _ fun n _ => integrable_cost hf n
  constructor
  · intro hi
    have hnorm : Integrable (fun x => 32 * |f x|) μ := by
      simpa only [Real.norm_eq_abs] using hi.norm.const_mul 32
    refine ⟨∫ x, 32 * |f x| ∂μ,fun N => ?_⟩
    rw [← hS N]
    exact integral_mono (hSi N) hnorm fun x => sum_le (f x) N
  · rintro ⟨C,hC⟩
    let G (N : ℕ) (x : X) := 128 * (1 + S N x)
    have hGi (N : ℕ) : Integrable (G N) μ :=
      ((integrable_const (1:ℝ)).add (hSi N)).const_mul _
    have hG₀ (N : ℕ) (x : X) : 0 ≤ G N x :=
      mul_nonneg (by norm_num) (add_nonneg zero_le_one (sum_nonneg fun n _ => cost_nonneg n (f x)))
    have hmono (x : X) : Monotone (fun N => ENNReal.ofReal (G N x)) := by
      apply monotone_nat_of_le_succ
      intro N
      apply ENNReal.ofReal_le_ofReal
      simp only [G,S,sum_range_succ]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (le_add_of_nonneg_right (cost_nonneg N (f x))) _)
        (by norm_num)
    have hG (N : ℕ) : (∫ x, G N x ∂μ) ≤ 128 * (μ.real Set.univ + C) := by
      change (∫ x, 128 * (1 + S N x) ∂μ) ≤ _
      rw [integral_const_mul,integral_add (integrable_const 1) (hSi N),integral_const,
        smul_eq_mul,mul_one,hS N]
      exact mul_le_mul_of_nonneg_left (add_le_add_right (hC N) _) (by norm_num)
    refine ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    calc
      (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ∫⁻ x, ⨆ N, ENNReal.ofReal (G N x) ∂μ := by
        apply lintegral_mono
        intro x
        obtain ⟨N,hN⟩ := le_sum (f x)
        change ‖f x‖ₑ ≤ ⨆ N, ENNReal.ofReal (G N x)
        rw [← ofReal_norm,Real.norm_eq_abs]
        exact (ENNReal.ofReal_le_ofReal hN).trans (le_iSup (fun N => ENNReal.ofReal (G N x)) N)
      _ = ⨆ N, ∫⁻ x, ENNReal.ofReal (G N x) ∂μ :=
        lintegral_iSup' (fun N => (hGi N).aemeasurable.ennreal_ofReal) (.of_forall hmono)
      _ ≤ ENNReal.ofReal (128 * (μ.real Set.univ + C)) := by
        apply iSup_le
        intro N
        rw [← ofReal_integral_eq_lintegral_ofReal (hGi N) (.of_forall (hG₀ N))]
        exact ENNReal.ofReal_le_ofReal (hG N)
      _ < ∞ := ENNReal.ofReal_lt_top

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Pulse
