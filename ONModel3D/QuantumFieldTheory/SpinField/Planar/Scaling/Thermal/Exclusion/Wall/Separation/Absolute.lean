module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A uniform implication for bounded tests under absolute continuity
of the limiting measures. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem small_integral (h : μ ≪ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ X : Ω → ℝ, Measurable X → (∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) →
      (∫ ω, X ω ∂ν) < δ → (∫ ω, X ω ∂μ) < ε := by
  by_contra! hf
  choose X hm hx hn hu using fun n : ℕ => hf (1 / (n + 1)) (by positivity)
  have hb (n : ℕ) (ω) : ‖X n ω‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hx n ω).1]
    exact (hx n ω).2
  have hz : Tendsto (fun n => ∫ ω, X n ω ∂ν) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n => integral_nonneg fun ω => (hx n ω).1) (fun n => (hn n).le)
  have ht : TendstoInMeasure ν X atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1:ENNReal) ≠ 0)
    have he := ENNReal.tendsto_ofReal hz
    rw [ENNReal.ofReal_zero] at he
    refine he.congr fun n => ?_
    have hi : Integrable (X n) ν :=
      .of_bound (hm n).aestronglyMeasurable 1 (.of_forall (hb n))
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
      lintegral_eNorm_of_nonneg (show 0 ≤ X n from fun ω => (hx n ω).1)]
    exact ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => (hx n ω).1)
  obtain ⟨s,_,hs⟩ := ht.exists_seq_tendsto_ae
  have hc := tendsto_integral_of_dominated_convergence (fun _ : Ω => (1:ℝ))
    (F := fun n => X (s n)) (fun n => (hm (s n)).aestronglyMeasurable)
    (integrable_const (μ := μ) _) (fun n => .of_forall (hb (s n))) (h.ae_le hs)
  simp only [Pi.zero_apply,integral_zero] at hc
  exact (not_le.mpr hε) (ge_of_tendsto hc (.of_forall fun n => hu (s n)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
