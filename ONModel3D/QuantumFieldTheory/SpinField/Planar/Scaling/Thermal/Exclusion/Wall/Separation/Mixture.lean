module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Passage
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Mixture
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Group.Tannery

/-! Test a countable positive mixture of angular laws with bounded
readings. The estimates work for an arbitrary filter, including a
joint width and lattice ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {Γ ι : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  {l : Filter ι} {D : ι → Set Site} {X : ι → Reading}
  {p : ProbabilityMeasure Γ} {V : ι → Γ → ProbabilityMeasure Spin}

def mix (p : ProbabilityMeasure Γ) (G : Γ → ProbabilityMeasure Spin) :=
  (mixture G (fun _ _ => measurable_of_countable _) p).toMeasure

instance (p : ProbabilityMeasure Γ) (G : Γ → ProbabilityMeasure Spin) :
    IsProbabilityMeasure (mix p G) := by unfold mix; infer_instance

theorem mix_integral (p : ProbabilityMeasure Γ) (G : Γ → ProbabilityMeasure Spin)
    {Y : Reading} (hy : Valid Y) :
    (∫ σ, Y σ ∂mix p G) =
      ∑' k, p.toMeasure.real {k} * ∫ σ, Y σ ∂(G k).toMeasure := by
  let κ : Kernel Γ Spin := ⟨fun k => (G k).toMeasure,measurable_of_countable _⟩
  have ht : Integrable (fun k => ∫ σ, Y σ ∂(G k).toMeasure) p.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    refine .of_forall fun k => ?_
    simpa using norm_integral_le_of_norm_le_const (μ := (G k).toMeasure) (f := Y)
      (C := 1) (.of_forall fun σ => by rw [Real.norm_eq_abs]; exact hy.abs σ)
  refine Eq.trans ?_ (integral_countable ht)
  exact Kernel.integral_comp (a := ()) (κ := Kernel.const Unit p.toMeasure) (η := κ)
    (f := Y) (hy.int (mix p G))

theorem mix_summable (p : ProbabilityMeasure Γ) : Summable fun k => p.toMeasure.real {k} := by
  have h := integral_countable (integrable_const (μ := p.toMeasure) (1 : ℝ))
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at h
  by_contra hn
  rw [tsum_eq_zero_of_not_summable hn] at h
  exact one_ne_zero h

omit [Countable Γ] [MeasurableSingletonClass Γ] in
theorem mix_bound (p : ProbabilityMeasure Γ) (G : Γ → ProbabilityMeasure Spin)
    {Y : Reading} (hy : Valid Y) (k : Γ) :
    ‖p.toMeasure.real {k} * ∫ σ, Y σ ∂(G k).toMeasure‖ ≤ p.toMeasure.real {k} := by
  rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg
    (integral_nonneg fun σ => (hy.2 σ).1))]
  refine mul_le_of_le_one_right measureReal_nonneg ?_
  simpa using integral_mono (hy.int (G k).toMeasure) (integrable_const (1:ℝ))
    (fun σ => (hy.2 σ).2)

theorem mix_limit (p : ProbabilityMeasure Γ) (hx : ∀ i, Valid (X i))
    (h : ∀ k, Tendsto (fun i => ∫ σ, X i σ ∂(V i k).toMeasure) l (𝓝 0)) :
    Tendsto (fun i => ∫ σ, X i σ ∂mix p (V i)) l (𝓝 0) := by
  simp_rw [mix_integral p _ (hx _)]
  have hh (k) := (h k).const_mul (p.toMeasure.real {k})
  simp only [mul_zero] at hh
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (mix_summable p) hh
    (.of_forall fun i => mix_bound p (V i) (hx i))

theorem mix_member (V : ι → Γ → ProbabilityMeasure Spin) {k : Γ}
    (hp : 0 < p.toMeasure.real {k}) :
    Dominates l D (fun i => mix p (V i)) (fun i => (V i k).toMeasure) := by
  intro ε hε
  refine ⟨_,mul_pos hp hε,.of_forall fun i Y hy _ hq => ?_⟩
  rw [mix_integral p _ hy] at hq
  apply (mul_lt_mul_iff_right₀ hp).mp
  exact (Summable.le_tsum ((mix_summable p).of_norm_bounded (mix_bound p (V i) hy))
    k (fun _ _ => mul_nonneg measureReal_nonneg (integral_nonneg fun σ => (hy.2 σ).1))).trans_lt hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
