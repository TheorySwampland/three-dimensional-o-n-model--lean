module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start

/-! The intersection of the tests over the initial mirrors at a fixed order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start

open Finset MeasureTheory

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {μ : Measure Ω}
    {w : Ω → ℝ} {z : I → Ω → ℝ} {c : ℝ}

/-- Measurable event, with its actual pointwise representative. -/
structure Event (w : Ω → ℝ) : Prop where
  measurable : Measurable w
  value : ∀ σ, w σ = 0 ∨ w σ = 1

theorem Event.nonneg (h : Event w) (σ) : 0 ≤ w σ := by
  rcases h.value σ with e | e <;> simp [e]

theorem Event.le_one (h : Event w) (σ) : w σ ≤ 1 := by
  rcases h.value σ with e | e <;> simp [e]

theorem Event.int [IsFiniteMeasure μ] (h : Event w) : Integrable w μ := by
  refine Integrable.of_bound h.measurable.aestronglyMeasurable 1 (ae_of_all _ fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg σ)]
  exact h.le_one σ

/-- All mirrors of one order must pass. In particular the intersection is
the constant one when the list of mirrors is empty. -/
def joint (z : I → Ω → ℝ) (σ : Ω) : ℝ := ∏ i, z i σ

theorem joint_event (h : ∀ i, Event (z i)) : Event (joint z) := by
  refine ⟨Finset.measurable_fun_prod _ (fun i _ => (h i).measurable), fun σ => ?_⟩
  by_cases hz : ∃ i, z i σ = 0
  · obtain ⟨i, hi⟩ := hz
    exact Or.inl (prod_eq_zero (mem_univ i) hi)
  exact Or.inr (prod_eq_one fun i _ => ((h i).value σ).resolve_left fun hi => hz ⟨i,hi⟩)

theorem joint_le (h : ∀ i, Event (z i)) (i : I) (σ : Ω) : joint z σ ≤ z i σ := by
  rcases (h i).value σ with hi | hi
  · exact (prod_eq_zero (f := fun j => z j σ) (mem_univ i) hi).le.trans_eq hi.symm
  · exact (joint_event h).le_one σ |>.trans_eq hi.symm

theorem joint_loss [IsFiniteMeasure μ] (h : ∀ i, Event (z i))
    (hl : ∀ i, (∫ σ, (1-z i σ) ∂μ) ≤ c) :
    (∫ σ, (1-joint z σ) ∂μ) ≤ (Fintype.card I:ℝ) * c := by
  have hi (i) (_ : i ∈ univ) : Integrable (fun σ => 1 - z i σ) μ :=
    (integrable_const _).sub (h i).int
  have hh (σ) : 1 - joint z σ ≤ ∑ i, (1 - z i σ) := by
    have hp (i) (_ : i ∈ univ) : 0 ≤ 1 - z i σ := sub_nonneg.mpr ((h i).le_one σ)
    by_cases hz : ∃ i, z i σ = 0
    · obtain ⟨i, hi⟩ := hz
      refine (sub_le_self 1 ((joint_event h).nonneg σ)).trans ?_
      simpa only [hi, sub_zero] using single_le_sum hp (mem_univ i)
    have hj : joint z σ = 1 :=
      prod_eq_one fun i _ => ((h i).value σ).resolve_left fun hi => hz ⟨i,hi⟩
    rw [hj, sub_self]
    exact sum_nonneg hp
  refine (integral_mono ((integrable_const _).sub (joint_event h).int)
    (integrable_finsetSum _ hi) hh).trans ?_
  rw [integral_finsetSum _ hi]
  refine (sum_le_sum fun i _ => hl i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Start
end
