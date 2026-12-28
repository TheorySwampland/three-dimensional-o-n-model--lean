module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Projection

/-! # Bounded representatives of a projected coefficient -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {μ : Measure Ω} {K D : Ω × Ω → ℝ} {C ε : ℝ} {n : ℕ}

structure Row (μ : Measure Ω) (s : MeasurableSpace Ω) (f g : Ω → ℝ) : Prop where
  measurable : Measurable[s] g
  integrable : letI := m; Integrable g μ
  on_set : letI := m; ∀ A, MeasurableSet[s] A → (∫ x in A, g x ∂μ) = ∫ x in A, f x ∂μ

variable [IsProbabilityMeasure μ]

theorem row_exists (ha : mA ≤ m) {f : Ω → ℝ} (hf : Measurable f)
    (ht : 0 ≤ C) (hv : ∀ x, f x ∈ Set.Icc 0 C) :
    ∃ g : Ω → ℝ, Row μ mA f g ∧ ∀ x, g x ∈ Set.Icc 0 C := by
  let g := μ[f | mA]
  let u x := max 0 (min (g x) C)
  have hi : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall fun x =>
      (Real.norm_of_nonneg (hv x).1).trans_le (hv x).2)
  have hg : Measurable[mA] g := stronglyMeasurable_condExp.measurable
  have hu : u =ᵐ[μ] g := by
    have hm := condExp_mono (m := mA) hi (integrable_const C)
      (.of_forall fun x => (hv x).2)
    rw [condExp_const ha] at hm
    filter_upwards [hm,condExp_nonneg (m := mA)
      (show 0 ≤ᵐ[μ] f from .of_forall fun x => (hv x).1)] with x hx hy
    exact (congrArg (max (0:ℝ)) (min_eq_left hx)).trans (max_eq_right hy)
  refine ⟨u,⟨measurable_const.max (hg.min measurable_const),integrable_condExp.congr hu.symm,
    fun A hA => ?_⟩,fun _ => ⟨le_max_left _ _,max_le ht (min_le_right _ _)⟩⟩
  exact (integral_congr_ae (ae_restrict_of_ae hu)).trans (setIntegral_condExp ha hi hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
