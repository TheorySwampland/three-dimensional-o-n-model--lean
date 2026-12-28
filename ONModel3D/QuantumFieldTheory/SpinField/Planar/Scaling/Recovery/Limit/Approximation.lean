module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A bounded test may fail to be continuous on the zero set of one
continuous function. A continuous cutoff removes this set with a cost
measured entirely by a bounded continuous test. No metric on the field
space or countability hypothesis on the filter is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Limit

open Filter MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {r f : X → ℝ} {C : ℝ}

private def cut (r : X → ℝ) (n : ℕ) (x : X) : ℝ := min 1 ((n:ℝ) * r x)

private theorem cut_cont (hr : Continuous r) (n : ℕ) : Continuous (cut r n) :=
  continuous_const.min (continuous_const.mul hr)

omit [TopologicalSpace X] in
private theorem cut_mem (hp : ∀ x, 0 ≤ r x) (n : ℕ) (x : X) :
    cut r n x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (hp _)),min_le_left ..⟩

private theorem weighted (hr : Continuous r) (hp : ∀ x, 0 ≤ r x)
    (hf : ∀ x, 0 < r x → ContinuousAt f x) (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) :
    Continuous fun x => cut r n x * f x := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rcases (hp x).eq_or_lt with hz | h
  · have he : cut r n x = 0 := by simp [cut,← hz]
    change Tendsto _ (𝓝 x) (𝓝 (cut r n x * f x))
    rw [he,zero_mul]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hu := ((cut_cont hr n).tendsto x).mul_const C
    rw [he,zero_mul] at hu
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) hu
    rw [norm_mul,Real.norm_of_nonneg (cut_mem hp n y).1]
    exact mul_le_mul_of_nonneg_left (hC y) (cut_mem hp n y).1
  · exact (cut_cont hr n).continuousAt.mul (hf x h)

private def loss (r : X → ℝ) (C : ℝ) (n : ℕ) (x : X) := (1 - cut r n x) * C

omit [TopologicalSpace X] in
private theorem loss_le (hp : ∀ x, 0 ≤ r x) (hc : 0 ≤ C) (n : ℕ) (x : X) :
    ‖loss r C n x‖ ≤ C := by
  rw [loss,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (cut_mem hp n x).2),
    Real.norm_of_nonneg hc]
  exact mul_le_of_le_one_left hc (sub_le_self _ (cut_mem hp n x).1)

variable [MeasurableSpace X] [OpensMeasurableSpace X] {μ : ProbabilityMeasure X}

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
private theorem loss_cont (hr : Continuous r) (C : ℝ) (n : ℕ) :
    Continuous (loss r C n) := (continuous_const.sub (cut_cont hr n)).mul continuous_const

private theorem loss_limit (hr : Continuous r) (hp : ∀ x, 0 ≤ r x)
    (hμ : ∀ᵐ x ∂μ.toMeasure, 0 < r x) (hc : 0 ≤ C) :
    Tendsto (fun n => ∫ x, loss r C n x ∂μ.toMeasure) atTop (𝓝 0) := by
  rw [← integral_zero (μ := μ.toMeasure) (G := ℝ)]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (loss_cont hr C n).aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall (loss_le hp hc n)) ?_
  filter_upwards [hμ] with x hx
  refine tendsto_const_nhds.congr' ?_
  have hh := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hx
  filter_upwards [hh.eventually_ge_atTop 1] with n hn
  rw [loss,cut,min_eq_left hn,sub_self,zero_mul]

private theorem error (hr : Continuous r) (hp : ∀ x, 0 ≤ r x) (hc : 0 ≤ C)
    (hf : Measurable f) (hC : ∀ x, ‖f x‖ ≤ C) (n : ℕ) (ν : ProbabilityMeasure X) :
    dist (∫ x, f x ∂ν.toMeasure) (∫ x, cut r n x * f x ∂ν.toMeasure) ≤
      ∫ x, loss r C n x ∂ν.toMeasure := by
  have hi : Integrable f ν.toMeasure := .of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hi' : Integrable (fun x => cut r n x * f x) ν.toMeasure := by
    refine hi.mono (((cut_cont hr n).measurable.mul hf).aestronglyMeasurable) ?_
    refine .of_forall fun x => ?_
    rw [norm_mul,Real.norm_of_nonneg (cut_mem hp n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cut_mem hp n x).2
  have hl : Integrable (loss r C n) ν.toMeasure := .of_bound
    (loss_cont hr C n).aestronglyMeasurable C (.of_forall (loss_le hp hc n))
  rw [dist_eq_norm,← integral_sub hi hi']
  refine norm_integral_le_of_norm_le hl (.of_forall fun x => ?_)
  rw [← one_sub_mul,norm_mul,Real.norm_of_nonneg (sub_nonneg.mpr (cut_mem hp n x).2)]
  exact mul_le_mul_of_nonneg_left (hC x) (sub_nonneg.mpr (cut_mem hp n x).2)

variable {ι : Type*} {l : Filter ι} {ν : ι → ProbabilityMeasure X}

theorem off_zero (h : Tendsto ν l (𝓝 μ)) (hr : Continuous r) (hp : ∀ x, 0 ≤ r x)
    (hμ : ∀ᵐ x ∂μ.toMeasure, 0 < r x) (hf : Measurable f)
    (ha : ∀ x, 0 < r x → ContinuousAt f x) (hc : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C) :
    Tendsto (fun i => ∫ x, f x ∂(ν i).toMeasure) l
      (𝓝 (∫ x, f x ∂μ.toMeasure)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε / 3 := by positivity
  obtain ⟨n,hn⟩ := ((loss_limit hr hp hμ hc).eventually_lt_const he).exists
  have hw : ∀ x, ‖cut r n x * f x‖ ≤ C := by
    intro x
    rw [norm_mul,Real.norm_of_nonneg (cut_mem hp n x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cut_mem hp n x).2).trans (hC _)
  let F := BoundedContinuousFunction.ofNormedAddCommGroup _ (weighted hr hp ha hC n) C hw
  let E := BoundedContinuousFunction.ofNormedAddCommGroup _ (loss_cont hr C n) C (loss_le hp hc n)
  have H := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h
  filter_upwards [(H E).eventually_lt_const hn,Metric.tendsto_nhds.mp (H F) _ he] with i h₁ h₂
  have hu := (error hr hp hc hf hC n (ν i)).trans_lt h₁
  have hv := (error hr hp hc hf hC n μ).trans_lt hn
  have hv' := (dist_comm _ _).trans_lt hv
  have hg := (dist_triangle _ _ _).trans_lt (add_lt_add h₂ hv')
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hu hg).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Limit
end
