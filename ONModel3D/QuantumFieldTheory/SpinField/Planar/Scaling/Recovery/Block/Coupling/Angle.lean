module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Fixed.Mapped
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-! # Reading an unbounded window on a coupling

A single strictly increasing bounded continuous function of the
window suffices. Almost sure convergence along subsequences
allows removal of this function at each finite limiting value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling

open Filter MeasureTheory
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {F : ℕ → Ξ → Field 2} {G : Ξ → Field 2}

theorem angle (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (h : ∀ Y : Field 2 → ℝ, Continuous Y → (∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) →
      Tendsto (fun n => ∫ ξ, |Y (F n ξ) - Y (G ξ)| ∂ρ) atTop (𝓝 0))
    (f : SpinTest 2) :
    TendstoInMeasure ρ (fun n ξ => F n ξ f) atTop (fun ξ => G ξ f) := by
  let Y (ω : Field 2) := Real.sigmoid (ω f)
  have hy : Continuous Y := continuous_sigmoid.comp (continuous_eval_const _)
  have hY (ω) : Y ω ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.sigmoid_nonneg _,Real.sigmoid_le_one _⟩
  have ht := Joint.Fixed.in_measure (fun n => hy.measurable.comp (hF n))
    (fun _ _ => hY _) (hy.measurable.comp hG) (fun _ => hY _) (h Y hy hY)
  refine (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => ((continuous_eval_const f).measurable.comp (hF n)).aestronglyMeasurable)).mpr ?_
  intro u hu
  obtain ⟨v,hv,hv'⟩ := (ht.comp hu.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨v,hv,?_⟩
  filter_upwards [hv'] with ξ hξ
  refine tendsto_order.mpr ⟨fun t ht' => ?_,fun t ht' => ?_⟩
  · exact (hξ.eventually_const_lt (Real.sigmoid_lt ht')).mono
      fun _ hi => Real.sigmoid_lt_iff.mp hi
  exact (hξ.eventually_lt_const (Real.sigmoid_lt ht')).mono
    fun _ hi => Real.sigmoid_lt_iff.mp hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Coupling
end
