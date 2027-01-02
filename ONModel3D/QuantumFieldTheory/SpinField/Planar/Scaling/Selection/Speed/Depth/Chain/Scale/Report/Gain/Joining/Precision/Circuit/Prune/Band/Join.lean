module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion.Barrier
public import Mathlib.MeasureTheory.PiSystem
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.Linarith

/-! To identify a prediction on a joined sigma algebra, test intersections of an event from each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion

open MeasureTheory Filter Set
open scoped Classical

variable {Ω : Type} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} {X Z : Ω → ℝ}

def rectangles (m n : MeasurableSpace Ω) : Set (Set Ω) :=
  {u | ∃ s t, MeasurableSet[m] s ∧ MeasurableSet[n] t ∧ u = s ∩ t}

omit m₀ in
theorem rectangles_generate (m n : MeasurableSpace Ω) :
    m ⊔ n = MeasurableSpace.generateFrom (rectangles m n) := by
  refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
  · intro s hs
    exact MeasurableSpace.measurableSet_generateFrom ⟨s,univ,hs,.univ,(inter_univ s).symm⟩
  · intro t ht
    exact MeasurableSpace.measurableSet_generateFrom ⟨univ,t,.univ,ht,(univ_inter t).symm⟩
  rintro u ⟨s,t,hs,ht,rfl⟩
  exact ((show m ≤ m ⊔ n from le_sup_left) _ hs).inter
    ((show n ≤ m ⊔ n from le_sup_right) _ ht)

omit m₀ in
theorem rectangles_pi (m n : MeasurableSpace Ω) : IsPiSystem (rectangles m n) := by
  rintro _ ⟨s,t,hs,ht,rfl⟩ _ ⟨u,v,hu,hv,rfl⟩ _
  exact ⟨_,_,hs.inter hu,ht.inter hv,inter_inter_inter_comm s t u v⟩

theorem rectangle_integral (hm : m ≤ m₀) (hn : n ≤ m₀) (hx : Integrable X μ)
    (hz : Integrable Z μ)
    (h : ∀ s t, MeasurableSet[m] s → MeasurableSet[n] t →
      (∫ x in s ∩ t, X x ∂μ) = ∫ x in s ∩ t, Z x ∂μ)
    (U : Set Ω) (hU : MeasurableSet[m ⊔ n] U) :
    (∫ x in U, X x ∂μ) = ∫ x in U, Z x ∂μ := by
  have hle := sup_le hm hn
  have h₀ : (∫ x, X x ∂μ) = ∫ x, Z x ∂μ := by simpa using h univ univ .univ .univ
  induction U,hU using MeasurableSpace.induction_on_inter (rectangles_generate m n)
      (rectangles_pi m n) with
  | empty => simp
  | basic _ hu =>
    obtain ⟨s,t,hs,ht,rfl⟩ := hu
    exact h s t hs ht
  | compl u hu ih =>
    have h₁ := integral_add_compl (hle _ hu) hx
    have h₂ := integral_add_compl (hle _ hu) hz
    rw [ih,h₀] at h₁
    exact add_left_cancel (h₁.trans h₂.symm)
  | iUnion u hu hm ih =>
    rw [integral_iUnion (fun i => hle _ (hm i)) hu hx.integrableOn,
      integral_iUnion (fun i => hle _ (hm i)) hu hz.integrableOn]
    exact tsum_congr ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Portion
end
