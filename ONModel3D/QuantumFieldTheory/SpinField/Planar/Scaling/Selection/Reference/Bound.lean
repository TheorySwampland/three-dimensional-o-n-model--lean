module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Source
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Compactness
import Mathlib.Tactic.Positivity

/-! A common real source bound on one seminorm ball yields joint tightness
and convergence of all moments along a subsequence. The seminorm may have
a kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory Filter
open scoped Topology

/-- The radius is incorporated in the seminorm. The bound only concerns
a single source, with both colors allowed to be nonzero. -/
def Bounded (p : Seminorm ℝ (SpinTest 2)) (B : ℝ) (μ : FieldLaw 2) : Prop :=
  ∀ f, p f ≤ 1 →
    Integrable (fun ω => Real.exp (ω f)) μ.toMeasure ∧
    (∫ ω, Real.exp (ω f) ∂μ.toMeasure) ≤ B

variable {p : Seminorm ℝ (SpinTest 2)} {B : ℝ} {μ : FieldLaw 2}

theorem Bounded.nonneg (h : Bounded p B μ) : 0 ≤ B :=
  (integral_nonneg fun _ => (Real.exp_pos _).le).trans (h 0 (by simp)).2

theorem Bounded.absolute (h : Bounded p B μ) (f) (hf : p f ≤ 1) :
    Integrable (fun ω => Real.exp |ω f|) μ.toMeasure ∧
    (∫ ω, Real.exp |ω f| ∂μ.toMeasure) ≤ B + B := by
  obtain ⟨hi, hu⟩ := h f hf
  obtain ⟨hi', hu'⟩ := h (-f) (by simpa using hf)
  have he (ω : Field 2) : Real.exp |ω f| ≤ Real.exp (ω f) + Real.exp (ω (-f)) := by
    rw [map_neg]
    exact Real.exp_abs_le _
  have hc : Continuous (fun ω : Field 2 => Real.exp |ω f|) :=
    (continuous_eval_const f).abs.rexp
  have hi'' := (hi.add hi').mono_nonneg hc.aestronglyMeasurable
    (.of_forall fun _ => (Real.exp_pos _).le) (.of_forall he)
  refine ⟨hi'', (integral_mono hi'' (hi.add hi') he).trans ?_⟩
  rw [integral_add' hi hi']
  exact add_le_add hu hu'

private theorem Bounded.scaled (h : Bounded p B μ) (m : ℕ) (f : SpinTest 2)
    {r : ℝ} (hr : p f < r) :
    Integrable (fun ω => (ω f) ^ (2*m)) μ.toMeasure ∧
      (∫ ω, (ω f) ^ (2*m) ∂μ.toMeasure) ≤ (2*m).factorial * (B+B) * r ^ (2*m) := by
  have hr' := (apply_nonneg p f).trans_lt hr
  let g := r⁻¹ • f
  have hg : p g ≤ 1 := by
    rw [show g = _ from rfl, map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hr'.le]
    exact (inv_mul_le_iff₀ hr').mpr (by simpa using hr.le)
  obtain ⟨hi, hb⟩ := h.absolute g hg
  have hbound (ω : Field 2) : (ω f) ^ (2*m) ≤
      (2*m).factorial * Real.exp |ω g| * r ^ (2*m) := by
    have he : ω g * r = ω f := by
      rw [show g = _ from rfl, map_smul, smul_eq_mul, mul_comm, mul_inv_cancel_left₀ hr'.ne']
    calc (ω f) ^ (2*m)
        = |ω g| ^ (2*m) * r ^ (2*m) := by
          rw [(even_two_mul m).pow_abs, ← mul_pow, he]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀' (by positivity : (0:ℝ) < (2*m).factorial)).mp
          (Real.pow_div_factorial_le_exp _ (abs_nonneg _) _)) (pow_nonneg hr'.le _)
  have huv := (hi.const_mul ((2*m).factorial : ℝ)).mul_const (r ^ (2*m))
  have hc : Continuous (fun ω : Field 2 => (ω f) ^ (2*m)) :=
    (continuous_eval_const f).pow _
  have hj := huv.mono_nonneg hc.aestronglyMeasurable
    (.of_forall fun _ => (even_two_mul m).pow_nonneg _) (.of_forall hbound)
  refine ⟨hj, (integral_mono hj huv hbound).trans ?_⟩
  rw [integral_mul_const, integral_const_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (pow_nonneg hr'.le _)

theorem Bounded.even (h : Bounded p B μ) (m : ℕ) (f : SpinTest 2) :
    Integrable (fun ω => (ω f) ^ (2*m)) μ.toMeasure ∧
      (∫ ω, (ω f) ^ (2*m) ∂μ.toMeasure) ≤ (2*m).factorial * (B+B) * p f ^ (2*m) := by
  refine ⟨(h.scaled m f (lt_add_one _)).1, ?_⟩
  have ht : Tendsto (fun r => ((2*m).factorial : ℝ) * (B+B) * r ^ (2*m))
      (𝓝[>] (p f)) (𝓝 (((2*m).factorial : ℝ) * (B+B) * p f ^ (2*m))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).pow _ |>.const_mul _
  exact ge_of_tendsto ht (eventually_mem_nhdsWithin.mono fun _ hr => (h.scaled m f hr).2)

theorem uniform_even {u : ℕ → FieldLaw 2} (h : ∀ n, Bounded p B (u n)) :
    OrderedPhase.HasUniformEvenMoments u p := by
  intro m
  have hB := (h 0).nonneg
  exact ⟨(2*m).factorial * (B+B), by positivity, fun j => (h j).even m⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
